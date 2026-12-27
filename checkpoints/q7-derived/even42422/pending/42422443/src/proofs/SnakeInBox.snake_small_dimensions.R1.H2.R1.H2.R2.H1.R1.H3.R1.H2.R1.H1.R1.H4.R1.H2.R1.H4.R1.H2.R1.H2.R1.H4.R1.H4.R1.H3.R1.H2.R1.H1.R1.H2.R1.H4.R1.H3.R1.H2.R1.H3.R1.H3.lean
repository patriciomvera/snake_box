import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s41655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 909804095912099852) (lf 57349)) (node (lf 6936696433977169445004) (lf 9298113855443775946768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7010609527555859234970) (lf 8265123225404600696878) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 122609103093796) (lf 876645) (lf 876645))) (node (node (lf 9731907719) (lf 3506487) (lf 101158828245028) (lf 9731907719)) (node (lf 56628540203047) (lf 7822284261949826400280) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504854511682) (lf 8265105220901695832128) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 891817741525762098) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361882121) (lf 3309929) (lf 6936804527508742930474) (lf 44531361882121)) (node (lf 12684976269) (lf 7600923335263932383260) (lf 12684976269) (lf 12684976269)) (node (lf 7583965263) (lf 122604673818632) (lf 7583965263) (lf 7583965263)) (node (lf 16443662549) (lf 111057050402890) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159251) (lf 7895909104260166680592) (lf 1044936275599687736) (lf 12282159251)) (node (lf 31339772796967) (lf 9298023796645367906344) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 105012756348940) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619388) (lf 6936804508817045258248) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1089541) (lf 3522833) (lf 1098959680723779604) (lf 1089541)) (node (lf 1319063) (lf 6198808653873847435288) (lf 1319063) (lf 1319063)) (node (lf 106115557187741) (lf 9150449851752004452406) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 860288695038050342) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 3522881) (lf 1044936275599491108) (lf 5033271307)) (node (lf 1035927981531652230) (lf 8855392002071987912728) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15570878660) (lf 8265096221399022469198) (lf 15570878660) (lf 15570878660)) (node (lf 16175194319) (lf 1004410481391730744) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662170764) (lf 3424633) (lf 882806686598234160) (lf 87970662170764)) (node (lf 1071961176664260774) (lf 8265096193911231774748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309248215) (lf 860278797419986952) (lf 16309248215) (lf 16309248215)) (node (lf 16577781943) (lf 134155384815696) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 6715398548333900709904) (lf 9003002003250161090620) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 8855401018067335692328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 860280997248581652) (lf 6241869909) (lf 6241869909)) (node (lf 1056887) (lf 9003001974662858768392) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 7231952420594004721684) (lf 13221666949)) (node (lf 2214830097) (lf 7084306412609045069848) (lf 2214830097) (lf 2214830097)) (node (lf 16980091037) (lf 8043645209526441345082) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 846770194809847850) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946296333) (lf 3457357) (lf 1044956066809085988) (lf 1946296333)) (node (lf 57728185999397) (lf 6420223628153316507676) (lf 57728185999397) (lf 57728185999397)) (node (lf 128657491869899) (lf 9150666037728258162766) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175194345) (lf 1044940129527726140) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269907) (lf 3473791) (lf 1098986069003108400) (lf 1269907)) (node (lf 11216124835161333628944) (lf 9298275991627431346204) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 64327672045637) (lf 1004413776705437704) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775456441) (lf 666607514057605128) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361555) (lf 8264961079325340647440) (lf 9003056054142271029322) (lf 10537361555)) (node (lf 11511308769138242404392) (lf 7822239238048180518958) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 123709890977949) (lf 1004411578487455764) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 6789149493632830849036) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 1098959680724140052) (lf 11208417415)) (node (lf 12953329809) (lf 8264925054926368129048) (lf 12953329809) (lf 12953329809)) (node (lf 96718788228421268288241696) (lf 9298239979323086733370) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257833) (lf 111063492804656) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956875) (lf 3440987) (lf 846767994779959334) (lf 9731956875)) (node (lf 1044936279962468488) (lf 7895990175650529263644) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249052440094292082700) (lf 9150566962934502342742) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 2007157) (lf 1098986069003329604) (lf 2007157) (lf 2007157))) (node (node (lf 10537345173) (lf 6862873421732043227152) (lf 7231970454783723536440) (lf 10537345173)) (node (lf 12685090995) (lf 9150404808059149271080) (lf 12685090995) (lf 12685090995)) (node (lf 16577650887) (lf 860278797688422412) (lf 16577650887) (lf 16577650887)) (node (lf 8255135803) (lf 1044909887320260616) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 8265006115321614434320) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16711622809) (lf 8265006131814288850990) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 105014769303588) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 7453313345080875483148) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 990868890010124300) (lf 548869)) (node (lf 8117414155484147122316) (lf 9150548910053085855760) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227823600260169882) (lf 9298167915131978907694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 120959097602084) (lf 942183) (lf 942183))) (node (node (lf 84122371432581) (lf 3359035) (lf 111055640854564) (lf 84122371432581)) (node (lf 100617059377319) (lf 8855301930079440338968) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430101703) (lf 8265123235300205346880) (lf 14430101703) (lf 14430101703)) (node (lf 1974507) (lf 1004413779524010034) (lf 1974507) (lf 1974507))) (node (node (lf 44533509529617) (lf 3408241) (lf 7453367404769078444074) (lf 44533509529617)) (node (lf 12617859212) (lf 8265006121918684200988) (lf 12617859212) (lf 12617859212)) (node (lf 62127843434513) (lf 105014501302310) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549845) (lf 1004423676739420234) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429905047) (lf 6420223621556246741008) (lf 882808886426894396) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 8265069178910537269288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 990868890211549196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025498824769596) (lf 7231970428395444469768) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 765693303735009300) (lf 4630585349)) (node (lf 1269911) (lf 7084252369413516525592) (lf 1269911) (lf 1269911)) (node (lf 16980091067) (lf 9150512902146787754038) (lf 16980091067) (lf 16980091067)) (node (lf 7986815079) (lf 882796792805621798) (lf 7986815079) (lf 7986815079))) (node (node (lf 10403029131) (lf 3260741) (lf 990895278289027108) (lf 10403029131)) (node (lf 22542605918217) (lf 8265105198911463276568) (lf 22542605918217) (lf 22542605918217)) (node (lf 15570878600) (lf 8043744299713359953998) (lf 15570878600) (lf 15570878600)) (node (lf 16040911055) (lf 990896933730746424) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 3187075) (lf 1098979471933243440) (lf 1543675923)) (node (lf 26941189333009) (lf 8043744272225569259548) (lf 26941189333009) (lf 26941189333009)) (node (lf 133055538446548) (lf 860285394489851912) (lf 133055538446548) (lf 133055538446548)) (node (lf 66528440393833) (lf 1099000919389798492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101715631349897) (lf 7822203192758487072784) (lf 8560199085085080240196) (lf 101715631349897)) (node (lf 1515577) (lf 8855419032465845207080) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 860285395295158292) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 6789068428839538032652) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 8560117993903508357140) (lf 1543577607)) (node (lf 4362346521) (lf 8043537104443686584344) (lf 4362346521) (lf 4362346521)) (node (lf 516155) (lf 9298023806540972556346) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 909832139498405930) (lf 1908841) (lf 1908841))) (node (node (lf 10537246859) (lf 3408207) (lf 828753594659766310) (lf 10537246859)) (node (lf 57727649128457) (lf 7822176177757792567324) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053962173398212746) (lf 8265105231896812109908) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7986913395) (lf 909834883244310596) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182728842672787832836) (lf 837748700024881168) (lf 1044946171204288560) (lf 10182728842672787832836)) (node (lf 11289920815357227327522) (lf 7822203205952626606120) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14832804037) (lf 990896930509520904) (lf 14832804037) (lf 14832804037)) (node (lf 141303956185273) (lf 6936642379230459625480) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 7084387473004291375120) (lf 9003056064037875679324) (lf 12550627475)) (node (lf 12416639145) (lf 9150404811357684154414) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218709) (lf 105013293219860) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023647) (lf 7231889365801174908940) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122313) (lf 3359023) (lf 91262686642212) (lf 1122313)) (node (lf 303139) (lf 7084369463003828371480) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 8043708263219759530048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712016041) (lf 6375997488) (lf 16712016041) (lf 16712016041))) (node (node (lf 11745222795) (lf 3375457) (lf 9002893904764476096550) (lf 11745222795)) (node (lf 10994520702000933650442) (lf 9150368772665060474908) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535523139599) (lf 9298167937122211463254) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727329300565) (lf 1004413780866187334) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10537312389) (lf 7895891089861657165840) (lf 8117414170323392626744) (lf 10537312389)) (node (lf 16443220147) (lf 7896044225443127574568) (lf 16443220147) (lf 16443220147)) (node (lf 8120885333) (lf 860285394758287372) (lf 8120885333) (lf 8120885333)) (node (lf 16980598971) (lf 8117315064743311228936) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663780156267462668) (lf 7822347307946563190800) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9150449853405433495704) (lf 7822347324439237607470) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1827031) (lf 97862910623780) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 9002839847275296391180) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 9003056020057410568204) (lf 77978150488493595035746308)) (node (lf 778273) (lf 9150566924451595370512) (lf 778273) (lf 778273)) (node (lf 68723570860061) (lf 7084387493895012302902) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 134153237332004) (lf 1925351) (lf 1925351))) (node (node (lf 11342520453) (lf 3522875) (lf 134148203610148) (lf 11342520453)) (node (lf 127005875314855) (lf 7896134288639582126104) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430036103) (lf 8855446067257749012544) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 1004423675128807474) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 8560280135584721895466) (lf 82209907429036952849072140)) (node (lf 61026184060967) (lf 7822347314543632957468) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192721) (lf 860264503768612872) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 1098989367538212938) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797333) (lf 7600815242275805528080) (lf 909830484191166524) (lf 2214797333)) (node (lf 101717107957911) (lf 7896161319033439420456) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 1098983321835044876) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 7453367386077380771848) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 9002776801278559600660) (lf 2483200005)) (node (lf 1237135) (lf 8043483061248158040088) (lf 1237135) (lf 1237135)) (node (lf 1581245) (lf 8265105215404137693238) (lf 1581245) (lf 1581245)) (node (lf 7986798663) (lf 1004413778718703654) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3227975) (lf 1044942872669356068) (lf 13624270987)) (node (lf 57727649128487) (lf 9150566928849641881624) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181295691) (lf 9298122896727891165262) (lf 7181295691) (lf 7181295691)) (node (lf 1974385) (lf 1099000916973879352) (lf 1974385) (lf 1974385))) (node (node (lf 3422773267) (lf 3416479) (lf 103359462211632) (lf 3422773267)) (node (lf 62125695688721) (lf 9298122869240100470812) (lf 62125695688721) (lf 62125695688721)) (node (lf 133055538446482) (lf 860290892048072712) (lf 133055538446482) (lf 133055538446482)) (node (lf 8121131113) (lf 630578717038575624) (lf 8121131113) (lf 8121131113))) (node (node (lf 828746454143238280) (lf 8855220860888101011472) (lf 1098986069003206724) (lf 828746454143238280)) (node (lf 31339772715033) (lf 9150593959243499175976) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 1004403881905946644) (lf 6510321693) (lf 6510321693)) (node (lf 909407) (lf 747674506507878412) (lf 909407) (lf 909407)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 9002857866071852417044) (lf 2617434119)) (node (lf 6510092321) (lf 9297915701458217795608) (lf 6510092321) (lf 6510092321)) (node (lf 1564859) (lf 8855392020763685584954) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 122607492284464) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10537246853) (lf 3244369) (lf 990883183661023270) (lf 10537246853)) (node (lf 101716168335497) (lf 8855193845887406506012) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241738821) (lf 8265123246295321624660) (lf 6241738821) (lf 6241738821)) (node (lf 16846332147) (lf 122608700489796) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046451145187332) (lf 954868679756505152) (lf 134148203872304) (lf 10182981046451145187332)) (node (lf 12282388627) (lf 9150368779262130241576) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 1098983321566609416) (lf 14295802005) (lf 14295802005)) (node (lf 1121531563521933496) (lf 747672307484622856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698373275) (lf 8264979093723850162192) (lf 14698373275) (lf 14698373275)) (node (lf 101717107875993) (lf 7822257252446690033710) (lf 101717107875993) (lf 101717107875993)) (node (lf 1135030266232520916) (lf 990873288258060308) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445859000902036996286) (lf 882782497342357516) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 79790579942186610048679940) (lf 3162419) (lf 91264834125860) (lf 79790579942186610048679940)) (node (lf 1315073083908046852) (lf 9150404799263056248856) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 565315) (lf 9298086860234290741312) (lf 565315) (lf 565315)) (node (lf 8255266859) (lf 122610311200816) (lf 8255266859) (lf 8255266859))) (node (node (lf 13892968591) (lf 3490145) (lf 990883183661285414) (lf 13892968591)) (node (lf 90068884532267569981440010) (lf 8855256896282189807644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813078204559) (lf 8855446081551400173658) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087124272316500) (lf 990900782491205702) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1237015) (lf 9150269686876188377104) (lf 882806687403638840) (lf 1237015)) (node (lf 16443187349) (lf 9297996775047603634216) (lf 16443187349) (lf 16443187349)) (node (lf 8120885273) (lf 882810539720867852) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 8117333079141820743688) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730843) (lf 8855364976076177129488) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064422427) (lf 8855364992568851546158) (lf 33539064422427) (lf 33539064422427)) (node (lf 106390194929471084095471648) (lf 103360468844580) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 846753701128798220) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 891794094777729044) (lf 1138823)) (node (lf 516111) (lf 9298167898639304491024) (lf 516111) (lf 516111)) (node (lf 1423205656064114716) (lf 7600923349557583544374) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852597349) (lf 105014500917286) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342651529) (lf 3375425) (lf 891813885987192868) (lf 11342651529)) (node (lf 819750800968704134) (lf 9150512885654113337368) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15637995717) (lf 9298239982621621616704) (lf 15637995717) (lf 15637995717)) (node (lf 7584210991) (lf 860290895269298232) (lf 7584210991) (lf 7584210991))) (node (node (lf 88520417976457) (lf 3277173) (lf 909824986230177840) (lf 88520417976457)) (node (lf 91277957943849737030778894) (lf 8855364982673246896156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150803) (lf 1004384089891045384) (lf 14430150803) (lf 14430150803)) (node (lf 16712130743) (lf 122610311200848) (lf 16712130743) (lf 16712130743))) (node (node (lf 3825410057) (lf 8264898028930557345808) (lf 990895278289190972) (lf 3825410057)) (node (lf 100617327796375) (lf 9150539916047970631720) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 81370236092436) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 990866690986868744) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 81369229557780) (lf 10000343173)) (node (lf 1826959) (lf 9297861658262689251352) (lf 1826959) (lf 1826959)) (node (lf 16980123837) (lf 9298239977124063477814) (lf 16980123837) (lf 16980123837)) (node (lf 15638257863) (lf 1004423674323501094) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 1098989367538040868) (lf 7453250302387237781643)) (node (lf 31339370061861) (lf 9298167903037351002136) (lf 31339370061861) (lf 31339370061861)) (node (lf 129207314800843) (lf 9298140911126400680014) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312605488242360368) (lf 1004411581171810364) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220755) (lf 3539325) (lf 909834881834975280) (lf 1220755)) (node (lf 62126769446929) (lf 9150593952646429409308) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820693) (lf 891817738707189768) (lf 6241820693) (lf 6241820693)) (node (lf 8121032761) (lf 6936606350433440595976) (lf 8121032761) (lf 8121032761))) (node (node (lf 1946378259) (lf 7084369458605781860368) (lf 990900775847329862) (lf 1946378259)) (node (lf 66524816023593) (lf 9298275998224501112872) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 882786897200971796) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 909804095509135372) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 9002893894868871446548) (lf 11208302727)) (node (lf 15100813469) (lf 7600842268271616311320) (lf 15100813469) (lf 15100813469)) (node (lf 35738222010417) (lf 8855419042361449857082) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282196226605860028456) (lf 107758515421232) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5301739535) (lf 3277145) (lf 7231952430489609371686) (lf 5301739535)) (node (lf 101166412513416) (lf 6862972507520915324956) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436383245) (lf 9150666041026793046100) (lf 5436383245) (lf 5436383245)) (node (lf 16577880243) (lf 1044942878508122180) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 5756068777307456864272) (lf 7231952437086679138354) (lf 10537312403)) (node (lf 16308920467) (lf 7600878305864728363048) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206549) (lf 666609717040283660) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615723) (lf 846751500763168776) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537050976269) (lf 7600923328666862616592) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526425) (lf 9297996778346138517550) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232471708) (lf 1098959680724262932) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067553) (lf 1044912086343614476) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740061028098951421958) (lf 3326259) (lf 828755793682972708) (lf 9740061028098951421958)) (node (lf 1315106069256880132) (lf 8855274908481676066840) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 11953940565910645915652) (lf 8855392024062220468288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925323) (lf 134155384815664) (lf 1925323) (lf 1925323))) (node (node (lf 26939175854093) (lf 3195235) (lf 882798990016774186) (lf 26939175854093)) (node (lf 12550758539) (lf 8264979100320919928860) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998050958) (lf 9150666047623862812768) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320661) (lf 1098987173548294214) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268893331) (lf 6862891436130552741904) (lf 909828285167910968) (lf 10268893331)) (node (lf 134152768077972) (lf 8043645199630836695080) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120967193) (lf 1004411577950584844) (lf 8120967193) (lf 8120967193)) (node (lf 68727732084829) (lf 74772159791112) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506840682637) (lf 8043735258429244735504) (lf 121506840682637) (lf 121506840682637)) (node (lf 94905178124558541550600218) (lf 9150539919346505515054) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 108864469516324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 882782498147827724) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 8117477196528920117260) (lf 90117)) (node (lf 8117288054694580748428) (lf 8043744265628499492880) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150620029098) (lf 9298140893534214635566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 12818448420) (lf 942181) (lf 942181))) (node (node (lf 92919001325703) (lf 3522871) (lf 103358119936036) (lf 92919001325703)) (node (lf 88859811120685952419553314) (lf 7896071238244798824472) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027664488512300269574) (lf 8855401031261475225664) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 891810589130145842) (lf 16846250155) (lf 16846250155))) (node (node (lf 26940249612301) (lf 3342697) (lf 7231952432688632627242) (lf 26940249612301)) (node (lf 1548459) (lf 7822284264148849655836) (lf 1548459) (lf 1548459)) (node (lf 5436465169) (lf 105012756471820) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028053) (lf 122609103142986) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642899) (lf 8264843985735028801552) (lf 1098979471933440056) (lf 14429642899)) (node (lf 65424767508531) (lf 7822347321140702724136) (lf 65424767508531) (lf 65424767508531)) (node (lf 12765696389844770185290) (lf 76972189941772) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 114852675792889672658288700) (lf 7231952413996934955016) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3178773) (lf 747678905225494548) (lf 872488965)) (node (lf 1319055) (lf 6420169582758764707864) (lf 1319055) (lf 1319055)) (node (lf 139101174472891) (lf 9298023804341949300790) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 1004403883113906214) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3547567) (lf 1098979471933243428) (lf 2885804043)) (node (lf 1384489) (lf 9150539907251877609496) (lf 1384489) (lf 1384489)) (node (lf 13289160840) (lf 8855392031758801862734) (lf 13289160840) (lf 13289160840)) (node (lf 16175194287) (lf 891817741928415288) (lf 16175194287) (lf 16175194287))) (node (node (lf 87970662170760) (lf 3449251) (lf 909828284765110320) (lf 87970662170760)) (node (lf 1071961176664260750) (lf 8855392004271011168284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14698602643) (lf 1004393985495842824) (lf 14698602643) (lf 14698602643)) (node (lf 16577650871) (lf 1044956072647655516) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954912905) (lf 6862972500923845558288) (lf 9003056046445689634876) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 9150548923247225389096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 1004396185324437524) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 9003056017858387312648) (lf 1056879) (lf 1056879)))) (node (node (node (lf 882786900221427845) (lf 3473695) (lf 7453313349478921994260) (lf 882786900221427845)) (node (lf 4362346525) (lf 7600815246673852039192) (lf 4362346525) (lf 4362346525)) (node (lf 16980091037) (lf 8265006138411358617658) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 882810541734133802) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887580933094851559428) (lf 3490125) (lf 1098999263142838308) (lf 9887580933094851559428)) (node (lf 57727112224777) (lf 6715371533333206204444) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593516682) (lf 9298239990318203011150) (lf 119860593516682) (lf 119860593516682)) (node (lf 17248952553) (lf 891820491177246788) (lf 17248952553) (lf 17248952553))) (node (node (lf 1466515) (lf 3506559) (lf 108857020432432) (lf 1466515)) (node (lf 1466419) (lf 6715398561528040243240) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 105012487913480) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283625) (lf 6272559592575707807752) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 8855256889685120040976) (lf 1044956066809086032) (lf 10537361547)) (node (lf 11511308765289750265880) (lf 7896026214343152943150) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766869) (lf 909832138022010900) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056415) (lf 7231871351402665394188) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355901063) (lf 3260715) (lf 8560280123490093989908) (lf 13355901063)) (node (lf 15100813457) (lf 8855220865286147522584) (lf 15100813457) (lf 15100813457)) (node (lf 96718788228421268288176160) (lf 9298276008120105762874) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16712081641) (lf 122609103093808) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731956871) (lf 3490139) (lf 7453367402570055188518) (lf 9731956871)) (node (lf 127555698237576) (lf 8043564128240474112028) (lf 127555698237576) (lf 127555698237576)) (node (lf 1495245659191148556) (lf 9298140915524447191126) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 66528306159701) (lf 1099000917779185732) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876933) (lf 7084234350616960499728) (lf 7305757431078695960632) (lf 10268876933)) (node (lf 12416606357) (lf 9297978760649094119464) (lf 12416606357) (lf 12416606357)) (node (lf 14430036119) (lf 1004393985764278284) (lf 14430036119) (lf 14430036119)) (node (lf 16980599027) (lf 747672308155727880) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 8855301925681393827856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115288604825) (lf 8855301942174068244526) (lf 106115288604825) (lf 106115288604825)) (node (lf 778319) (lf 93464864047140) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 828739302619283468) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 90119) (lf 3326211) (lf 1044912086343876620) (lf 90119)) (node (lf 8117414157133615890572) (lf 9298122862643030704144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548349) (lf 9150666020136072118318) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 120952655151140) (lf 942187) (lf 942187))) (node (node (lf 92918464454789) (lf 3391803) (lf 5369102372) (lf 92918464454789)) (node (lf 96218610196615) (lf 9150449835259330035736) (lf 96218610196615) (lf 96218610196615)) (node (lf 15503843527) (lf 8855419045659984740416) (lf 15503843527) (lf 15503843527)) (node (lf 2072811) (lf 122607492530226) (lf 2072811) (lf 2072811))) (node (node (lf 82208726765350394861289480) (lf 3441009) (lf 8560172049193664806954) (lf 82208726765350394861289480)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 107764958093380) (lf 7584096337) (lf 7584096337)) (node (lf 1135043461982863572) (lf 1044946177043005514) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7896026202252887867526) (lf 6715371526736136437776) (lf 8117450201319434911804) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 8855364989270316662824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853195) (lf 1004423672578670604) (lf 14832853195) (lf 14832853195)) (node (lf 16980599029) (lf 846751502105542664) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1409392645) (lf 3326229) (lf 7305676346494193844244) (lf 1409392645)) (node (lf 1269903) (lf 7600761203478323494936) (lf 1269903) (lf 1269903)) (node (lf 12685107357) (lf 8855392018564662329398) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 1004410480183771174) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3293509) (lf 1044938474622779428) (lf 11476770955)) (node (lf 57727112241189) (lf 8855401009271242670104) (lf 57727112241189) (lf 57727112241189)) (node (lf 15570862216) (lf 8265105228598277226574) (lf 15570862216) (lf 15570862216)) (node (lf 16040911023) (lf 990893079467360312) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 3219847) (lf 882808885621522480) (lf 1812111379)) (node (lf 62125695688745) (lf 8265105201110486532124) (lf 62125695688745) (lf 62125695688745)) (node (lf 119861130461330) (lf 1004400582565707784) (lf 119861130461330) (lf 119861130461330)) (node (lf 8121147497) (lf 1099005865245966440) (lf 8121147497) (lf 8121147497))) (node (node (lf 6789122479188201341064) (lf 7895990169053459496976) (lf 9002920942854914785348) (lf 6789122479188201341064)) (node (lf 35737953558569) (lf 9150566937645734903848) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 1004400583371014164) (lf 6510321749) (lf 6510321749)) (node (lf 1007727) (lf 7453151215494289850380) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 9002839851673342902292) (lf 2617319431)) (node (lf 6509830169) (lf 8264898033328603856920) (lf 6509830169) (lf 6509830169)) (node (lf 516151) (lf 8265069188806141919290) (lf 516151) (lf 516151)) (node (lf 66527500738601) (lf 93464864358442) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 86321394720901) (lf 3457359) (lf 846767993437683750) (lf 86321394720901)) (node (lf 57728185999369) (lf 7895963154052764991516) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436432453) (lf 8855401042256591503444) (lf 5436432453) (lf 5436432453)) (node (lf 7852679219) (lf 1004413780731969604) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187346) (lf 702645109250031640) (lf 1098989367538040880) (lf 10182981046451145187346)) (node (lf 11289920813158002606098) (lf 7895990182247599030312) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443482325) (lf 990866691188293640) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315284712) (lf 666607517010395144) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 7600896307069098344464) (lf 14698111123) (lf 14698111123)) (node (lf 12416639129) (lf 9297978763947629002798) (lf 12416639129) (lf 12416639129)) (node (lf 123709890928797) (lf 81370236452884) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023615) (lf 801717702841729036) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13745036271623) (lf 3506479) (lf 828753594659684388) (lf 13745036271623)) (node (lf 319523) (lf 7822239225953552613400) (lf 319523) (lf 319523)) (node (lf 9445602264933595545760) (lf 8265069192104676802624) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117024664621465768) (lf 14965932080) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892706443) (lf 3408225) (lf 891803991053746214) (lf 13892706443)) (node (lf 10994736881380318601250) (lf 9297942725255005323292) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100949364644900102929465358) (lf 9150666042126304673878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 108864469598278) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295474325) (lf 8043465042451602014224) (lf 8560136028093227171896) (lf 14295474325)) (node (lf 16443138197) (lf 8264979106917989695528) (lf 16443138197) (lf 16443138197)) (node (lf 5839167513) (lf 801717705861644300) (lf 5839167513) (lf 5839167513)) (node (lf 16846315739) (lf 8560036922513145774088) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 7896134284241535614992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 7896134300734210031662) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 122607492284452) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 7231970430594467725324) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 765693303332306964) (lf 1106053)) (node (lf 221199) (lf 9298140877041540218896) (lf 221199) (lf 221199)) (node (lf 68723839311901) (lf 7822257256844736544822) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 134155384815652) (lf 1990887) (lf 1990887))) (node (node (lf 92919001391241) (lf 3277117) (lf 1044932977064558628) (lf 92919001391241)) (node (lf 100617059360903) (lf 8043708241229526974488) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 9150593972437638709312) (lf 15503777927) (lf 15503777927)) (node (lf 7584211051) (lf 1044940128856637490) (lf 7584211051) (lf 7584211051))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 9003001993354556440618) (lf 82209907429036952849072136)) (node (lf 25841409253391) (lf 7896134290838605381660) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078771728) (lf 630578720997998600) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130803) (lf 1099000918181838922) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 7822176171160722800656) (lf 8117477222917199183932) (lf 31337759285257)) (node (lf 135802102669491) (lf 8043735271623384268840) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846119115) (lf 1098955282677751820) (lf 16846119115) (lf 16846119115)) (node (lf 17249050845) (lf 882780299124572168) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 828743699055116308) (lf 4630683653)) (node (lf 1564823) (lf 8264843990133075312664) (lf 1564823) (lf 1564823)) (node (lf 12953559197) (lf 8265123229802647207990) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 105014501179430) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3260743) (lf 1098986069003108388) (lf 11476885643)) (node (lf 31338833174537) (lf 9298140881439586730008) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181393995) (lf 8265123242996786741326) (lf 7181393995) (lf 7181393995)) (node (lf 62129454063665) (lf 882810542942093372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 3441021) (lf 990895278289027120) (lf 10134659219)) (node (lf 35737416572945) (lf 8265123215508996046876) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 882810539452432392) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 6272523563778688778248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 828750302635278472) (lf 9150368766067990708240) (lf 8560280149878373056580) (lf 828750302635278472)) (node (lf 66524279136297) (lf 9298167911833444024360) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 860290892853379092) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 76969035464716) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 882786896194338836) (lf 4765048839)) (node (lf 10805813401) (lf 6715398552731947221016) (lf 10805813401) (lf 10805813401)) (node (lf 1564855) (lf 9150539925943575281722) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 105015708942384) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 702640716170477700) (lf 3178841) (lf 1044926379994775590) (lf 702640716170477700)) (node (lf 128105521160359) (lf 9150341751067296202780) (lf 128105521160359) (lf 128105521160359)) (node (lf 5033730061) (lf 8855446078252865290324) (lf 5033730061) (lf 5033730061)) (node (lf 2007283) (lf 990899682979577924) (lf 2007283) (lf 2007283))) (node (node (lf 86321931657363) (lf 1135012667535654947) (lf 1044956066809086000) (lf 86321931657363)) (node (lf 16308953267) (lf 9297942731852075089960) (lf 16308953267) (lf 16308953267)) (node (lf 16443416725) (lf 1098953083654496264) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315186360) (lf 765686706262540296) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 8855274904083629555728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136901614297257) (lf 7896044228741662457902) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 1004423673115541524) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105473) (lf 909804095509233676) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9739988966106397196292) (lf 3195187) (lf 990883183660941348) (lf 9739988966106397196292)) (node (lf 1315106069458231330) (lf 7084387477402337886232) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 581699) (lf 7896161332227578953792) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 127556167467056) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 1044926379995037734) (lf 7600842263877932630150)) (node (lf 12550791339) (lf 9150404801462079504412) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 9150593986731289870426) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936101522781798484) (lf 990900776048754758) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 9297843639466133225488) (lf 8117450199120411656248) (lf 3691192343)) (node (lf 16443220117) (lf 7600923341861002149928) (lf 16443220117) (lf 16443220117)) (node (lf 8120967253) (lf 882782499154460684) (lf 8120967253) (lf 8120967253)) (node (lf 16846119099) (lf 828737101985349640) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 9150512881256066826256) (lf 88521223348365) (lf 88521223348365)) (node (lf 67624059232299) (lf 9150512897748741242926) (lf 67624059232299) (lf 67624059232299)) (node (lf 141302345474209) (lf 107764957872164) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249018081) (lf 8560136003903971360780) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 81369229459476) (lf 1204359)) (node (lf 778255) (lf 9150666003643397701648) (lf 778255) (lf 778255)) (node (lf 1423205656265465884) (lf 7822284278442500816950) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047258181) (lf 122606686961702) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 3408193) (lf 909828284765110308) (lf 6198790635083801870468)) (node (lf 1035927981531660455) (lf 9298086838244058185752) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13356277897) (lf 9298276011418640646208) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 882806686598291512) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 3309941) (lf 97861903990832) (lf 720655664502898824)) (node (lf 96218744414351) (lf 9150512887853136592924) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309248213) (lf 105012487553032) (lf 16309248213) (lf 16309248213)) (node (lf 16577880279) (lf 127556167467088) (lf 16577880279) (lf 16577880279))) (node (node (lf 84626873552489231146975240) (lf 8855193839290336739344) (lf 1044938474622943292) (lf 84626873552489231146975240)) (node (lf 135801968418983) (lf 9298113868637915480104) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 122605478903828) (lf 6510321755) (lf 6510321755)) (node (lf 16980353213) (lf 1044909887320621064) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 990873288056373268) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 6420223625954293252120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139101174472861) (lf 7600923351756606799930) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638257831) (lf 1044940128051331110) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3342667) (lf 120952453726244) (lf 1155085)) (node (lf 26940786647049) (lf 9150666008041444212760) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416439435) (lf 8855446074954330406990) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323012656) (lf 909830485197799484) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12013723795) (lf 3359103) (lf 107757508788272) (lf 12013723795)) (node (lf 11215908654132681310224) (lf 9298167905236374257692) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7852433477) (lf 1004411577682149384) (lf 7852433477) (lf 7852433477)) (node (lf 113643749955258445950943288) (lf 7231754255613330292744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959660571) (lf 7600878292670588829712) (lf 1098987168514834502) (lf 3959660571)) (node (lf 66524816023577) (lf 6863008546213539004462) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369885) (lf 1004410478975811604) (lf 8389369885) (lf 8389369885)) (node (lf 2105567) (lf 76971182948364) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 9002902902068126203924) (lf 13355786375)) (node (lf 10805780625) (lf 7822203197156533583896) (lf 10805780625) (lf 10805780625)) (node (lf 70922862567473) (lf 9150593969139103825978) (lf 70922862567473) (lf 70922862567473)) (node (lf 136905372803303) (lf 122608700391472) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3154239499) (lf 3342681) (lf 7453313359374526644262) (lf 3154239499)) (node (lf 127555698237606) (lf 7084333436405832597532) (lf 127555698237606) (lf 127555698237606)) (node (lf 6241787917) (lf 9298239993616737894484) (lf 6241787917) (lf 6241787917)) (node (lf 2056435) (lf 1044942872669577284) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670547) (lf 6198790635077291409424) (lf 828760193340211250) (lf 117108525670547)) (node (lf 133602945163411) (lf 7822239234749645635624) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 1004384090159480844) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 882780298319003656) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 7822284257551779889168) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711688377) (lf 7600923345159537033262) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1099000914557960212) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 1098955282677366796) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740061028098951421956) (lf 3359031) (lf 1044928579017981988) (lf 9740061028098951421956)) (node (lf 1368103) (lf 9150422813661565763608) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 9150539929242110165056) (lf 14295801989) (lf 14295801989)) (node (lf 1925291) (lf 1004403883919212594) (lf 1925291) (lf 1925291))) (node (node (lf 26939175854089) (lf 3342691) (lf 93463857463338) (lf 26939175854089)) (node (lf 15772115115) (lf 8855274910680699322396) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998018190) (lf 9298240000213807661152) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 1098987168514957382) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893319) (lf 7084252365015470014480) (lf 8117477220718175928376) (lf 10268893319)) (node (lf 134153036513428) (lf 8265006128515753967656) (lf 134153036513428) (lf 134153036513428)) (node (lf 1549304248956272724) (lf 909832137485139980) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 70926889558109) (lf 990866690986606600) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914386137229) (lf 8265096187314162008080) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399648939) (lf 8265105211006091182126) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 122608834625572) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248821441) (lf 8117450174931155845132) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 8560199054298754662412) (lf 155653)) (node (lf 8117414157133615939732) (lf 8265105194513416765456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029082) (lf 8855446057362144362542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827459) (lf 6375997476) (lf 827459) (lf 827459))) (node (node (lf 10268778631) (lf 3211577) (lf 107756703318052) (lf 10268778631)) (node (lf 88859811084653856798556166) (lf 8043645190834743672856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 9150548936441364922432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 1004411580500721714) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 3285391) (lf 828755795293700138) (lf 44533509398541)) (node (lf 1400973) (lf 7896071240443822080028) (lf 1400973) (lf 1400973)) (node (lf 62128917192783) (lf 105013293342740) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980582645) (lf 990902981514461258) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159239) (lf 9150287701274697891856) (lf 8560280143281303289912) (lf 12282159239)) (node (lf 30239992635415) (lf 7896134297435675148328) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955624935450) (lf 122604942393356) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 14020102025499227422780) (lf 828737103596027912) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 747678907372978196) (lf 1409359877)) (node (lf 1564833) (lf 6715317487938654404632) (lf 1564833) (lf 1564833)) (node (lf 1548475) (lf 8043708257722201391158) (lf 1548475) (lf 1548475)) (node (lf 1892455) (lf 860290894061338662) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3178821) (lf 909830483788398628) (lf 5033517067)) (node (lf 26940786663461) (lf 9298113859841822457880) (lf 26940786663461) (lf 26940786663461)) (node (lf 127556637982856) (lf 9150539936938691559502) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943823) (lf 1004411580903374904) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662154376) (lf 3473785) (lf 101160438923312) (lf 87970662154376)) (node (lf 1071961176664227982) (lf 9150539909450900865052) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215379) (lf 860280996443275272) (lf 16309215379) (lf 16309215379)) (node (lf 9150697582724241866934) (lf 1044957723861254236) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715631349909) (lf 7084333429808762830864) (lf 909834882237677636) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 9298122875837170237480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 105013292957716) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 666609713080860684) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1105927) (lf 3490079) (lf 828743700665794580) (lf 1105927)) (node (lf 6509830173) (lf 7822176175558769311768) (lf 6509830173) (lf 6509830173)) (node (lf 1564735) (lf 8855301948771138011194) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 891817740988891178) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3539277) (lf 1099005860212703268) (lf 86321394720907)) (node (lf 31339370061833) (lf 6862945485923151052828) (lf 31339370061833) (lf 31339370061833)) (node (lf 128656686538890) (lf 9298276019115222040654) (lf 128656686538890) (lf 128656686538890)) (node (lf 140753663541480) (lf 1004411581708681284) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220629) (lf 3539327) (lf 111056043720752) (lf 1220629)) (node (lf 63225878470707) (lf 6862972514117985091624) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045589) (lf 74773166686216) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283577) (lf 666607514862911496) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550643867) (lf 9150404794865009737744) (lf 1098999263142838352) (lf 12550643867)) (node (lf 11511308769138242289688) (lf 8264961095818015064110) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 121510733455517) (lf 909808494965243924) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056383) (lf 747674509326467084) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 9003001981259928535060) (lf 13356032135)) (node (lf 15101075617) (lf 9150368770466037219352) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268019740704) (lf 7822347334334842257472) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136905372803241) (lf 5369225264) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745239183) (lf 3539291) (lf 882796791798988838) (lf 11745239183)) (node (lf 1400875) (lf 8264925057125391384604) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8855446079352376918102) (lf 1695823) (lf 1695823)) (node (lf 68727597867109) (lf 909835989198389318) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 117108257235077) (lf 7600743184681767469072) (lf 7453331383668640809016) (lf 117108257235077)) (node (lf 16443187379) (lf 7084387486198430908456) (lf 16443187379) (lf 16443187379)) (node (lf 1108007568553853078) (lf 860280996711710732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 6789149491433807593480) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 9150449830861283524624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136902151184537) (lf 9150449847353957941294) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843423) (lf 12818186276) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 8117396131735627300876) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155655) (lf 3482023) (lf 1098955282677628940) (lf 155655)) (node (lf 270363) (lf 8265123208911926280208) (lf 270363) (lf 270363)) (node (lf 35738222026781) (lf 9298239972726016966702) (lf 35738222026781) (lf 35738222026781)) (node (lf 942147) (lf 122610311200804) (lf 942147) (lf 942147))) (node (node (lf 9731907717) (lf 3440955) (lf 120952453464100) (lf 9731907717)) (node (lf 127005338443943) (lf 9298023787849274884120) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893165191) (lf 9150566950839874437184) (lf 13893165191) (lf 13893165191)) (node (lf 2072817) (lf 990896933328093234) (lf 2072817) (lf 2072817))) (node (node (lf 82209907356971112272592904) (lf 3457393) (lf 9002893906963499352106) (lf 82209907356971112272592904)) (node (lf 26941189349415) (lf 9150449837458353291292) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223377) (lf 108864469721158) (lf 6510223377) (lf 6510223377)) (node (lf 8121147479) (lf 1044946171204460618) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 6862945479326081286160) (lf 8560172059089269456956) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 9150512894450206359592) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16846135515) (lf 1044940126306500620) (lf 16846135515) (lf 16846135515)) (node (lf 16980599005) (lf 8117414143935113560072) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 8117333085738890510356) (lf 2483134469)) (node (lf 1564827) (lf 7822122132363240767512) (lf 1564827) (lf 1564827)) (node (lf 16980091067) (lf 9150539923744552026166) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 1004411579695415334) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3342661) (lf 909834881834975268) (lf 13624254603)) (node (lf 31339370061863) (lf 9150548914451132366872) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 8855401038958056620110) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 1044940129259290680) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3375485) (lf 891816085010481200) (lf 3422724115)) (node (lf 35737416622097) (lf 8855401011470265925660) (lf 35737416622097) (lf 35737416622097)) (node (lf 133055269994642) (lf 860288693024784392) (lf 133055269994642) (lf 133055269994642)) (node (lf 70926621122665) (lf 1099005860212703327) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 720660063086346376) (lf 8043564121643404345360) (lf 990899676335702084) (lf 720660063086346376)) (node (lf 35737953558553) (lf 9298140890235679752232) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 860288693830090772) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 666609716033650700) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 7231970434992514236436) (lf 4764803079)) (node (lf 4362346513) (lf 8855193843688383250456) (lf 4362346513) (lf 4362346513)) (node (lf 516143) (lf 9150512904345811009594) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 1044940128319766570) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731940485) (lf 3490127) (lf 882796790993518630) (lf 9731940485)) (node (lf 89464347826477860678582308) (lf 8043537106642709839900) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6241787979) (lf 9150548947436481200212) (lf 6241787979) (lf 6241787979)) (node (lf 8255332403) (lf 107764957970500) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981044251920580612) (lf 864793387331960867) (lf 120952453726256) (lf 10182981044251920580612)) (node (lf 11289920815357025861650) (lf 8264925063722461151272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832803989) (lf 1004423672310235144) (lf 14832803989) (lf 14832803989)) (node (lf 9445854497302812360888) (lf 8117233999950018412552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 7822257235954015617040) (lf 12550627467) (lf 12550627467)) (node (lf 16711622839) (lf 7084387489496965791790) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 122605479264276) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 828739301008605196) (lf 1958111) (lf 1958111)))) (node (node (node (lf 22541666164741) (lf 3211569) (lf 882796790993436708) (lf 22541666164741)) (node (lf 352291) (lf 8264961083723387158552) (lf 352291) (lf 352291)) (node (lf 1153027620231151776) (lf 8855365002464456196160) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 120959097602096) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3440993) (lf 909818389563260966) (lf 11745222791)) (node (lf 10994736874783047434250) (lf 7084369465202851627036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100949364644900102929432590) (lf 9298239994716249522262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936103172250681444) (lf 108858027147334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14295408773) (lf 8264825971336519286800) (lf 9002857885863061717048) (lf 14295408773)) (node (lf 12685090965) (lf 8855274917277769089064) (lf 12685090965) (lf 12685090965)) (node (lf 8120967255) (lf 860288693293219852) (lf 8120967255) (lf 8120967255)) (node (lf 16846315707) (lf 9002758780282980319240) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 8043708236831480463376) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064487979) (lf 8043708253324154880046) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 105015708942372) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 7305757406889440149516) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 81367081975828) (lf 1138821)) (node (lf 778267) (lf 8855446040869469945872) (lf 778267) (lf 778267)) (node (lf 1423172670715281436) (lf 8855274924974350483510) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990891) (lf 860280998456541222) (lf 1990891) (lf 1990891))) (node (node (lf 10268844169) (lf 3326269) (lf 846777889042399268) (lf 10268844169)) (node (lf 127005875364007) (lf 8265069170114444247064) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 9298167925027583557696) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 1098983324385181746) (lf 7584211047) (lf 7584211047))) (node (node (lf 82209907429036952849055752) (lf 3178869) (lf 882803388063301680) (lf 82209907429036952849055752)) (node (lf 91277957943850287122169870) (lf 8043708243428550230044) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698602709) (lf 860268901815189512) (lf 14698602709) (lf 14698602709)) (node (lf 16712130791) (lf 120959097602128) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677893641) (lf 7895963147455695224848) (lf 8560199080687033729084) (lf 1677893641)) (node (lf 101717107859607) (lf 8265096200508301541416) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698504347) (lf 1099000914021089292) (lf 14698504347) (lf 14698504347)) (node (lf 16980549853) (lf 9002893888271801679880) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 846758097833033748) (lf 4630814725)) (node (lf 1826967) (lf 8855139800492854706200) (lf 1826967) (lf 1826967)) (node (lf 16980123837) (lf 9150593966940080570422) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 122606687223846) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3293511) (lf 111056043720740) (lf 13624369291)) (node (lf 57728185999399) (lf 8855446045267516456984) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979639883) (lf 8855419053356566134862) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323209296) (lf 882808887433527356) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10403094675) (lf 3473789) (lf 1044938474622779440) (lf 10403094675)) (node (lf 62126769446953) (lf 9298140883638609985564) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820741) (lf 882780300131205128) (lf 6241820741) (lf 6241820741)) (node (lf 8121131065) (lf 630578717843881992) (lf 8121131065) (lf 8121131065))) (node (node (lf 828750302635262088) (lf 9297942718657935556624) (lf 9003002007648207601732) (lf 828750302635262088)) (node (lf 66524279136281) (lf 9150666016837537234984) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369941) (lf 846758100181942292) (lf 8389369941) (lf 8389369941)) (node (lf 2105595) (lf 828739301008506892) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 8117450179329202356244) (lf 9597689991)) (node (lf 10805813393) (lf 6862972505321892069400) (lf 10805813393) (lf 10805813393)) (node (lf 1564847) (lf 9298113878533520130106) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 105015977410608) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1171471) (lf 3211609) (lf 1098969576328527910) (lf 1171471)) (node (lf 128104447402121) (lf 9297915703657241051164) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241738765) (lf 9150593983432754987092) (lf 6241738765) (lf 6241738765)) (node (lf 16443662515) (lf 990899676537126980) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 1135012667535679552) (lf 1098999263142838320) (lf 10268876947)) (node (lf 12550824083) (lf 6863008542915004121128) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206597) (lf 1099000913752653832) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410180968632) (lf 74770012209160) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1286173) (lf 9150422809263519252496) (lf 1286173) (lf 1286173)) (node (lf 136901614297241) (lf 8264979110216524578862) (lf 136901614297241) (lf 136901614297241)) (node (lf 1135030266232520860) (lf 1044940126843371540) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 76971183046668) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9740061023700435124228) (lf 3227955) (lf 1044926379994693668) (lf 9740061023700435124228)) (node (lf 10773348921001831055364) (lf 7822257240352062128152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 614467) (lf 8043735284817523802176) (lf 614467) (lf 614467)) (node (lf 1958123) (lf 134153237332016) (lf 1958123) (lf 1958123))) (node (node (lf 1187857) (lf 3539297) (lf 8560280133385698639910) (lf 1187857)) (node (lf 11745452171) (lf 7084387479601361141788) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998051014) (lf 9298167939321234718810) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250566740) (lf 1004423676470984774) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838675991) (lf 6198808649475800924176) (lf 8560172056890246201400) (lf 5838675991)) (node (lf 103366442500244) (lf 7822284270745919422504) (lf 103366442500244) (lf 103366442500244)) (node (lf 6510256153) (lf 891817738975625228) (lf 6510256153) (lf 6510256153)) (node (lf 9298289549712696230074) (lf 846751500763267080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682645) (lf 9298086833846011674640) (lf 121506840682645) (lf 121506840682645)) (node (lf 32439015923739) (lf 9298086850338686091310) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668572) (lf 107758515421220) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018049) (lf 9002857861673805905932) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 990873288056274964) (lf 1204363)) (node (lf 86441664369572614215221262) (lf 9298239956233342550032) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953559227) (lf 8265006136212335362102) (lf 12953559227) (lf 12953559227)) (node (lf 7047258149) (lf 860285396503117862) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3440961) (lf 101160438923300) (lf 1138699)) (node (lf 1035923583082487942) (lf 7896161310237346398232) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15637995657) (lf 7896161339924160348238) (lf 15637995657) (lf 15637995657)) (node (lf 16175194347) (lf 882810542673657912) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 3342709) (lf 990889780730806320) (lf 720655664502898824)) (node (lf 131403384971431) (lf 7896161312436369653788) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698586259) (lf 74773166325768) (lf 14698586259) (lf 14698586259)) (node (lf 16577880247) (lf 127550328922192) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122774184073) (lf 9150341744470226436112) (lf 1098981670956695612) (lf 84122774184073)) (node (lf 135801968418967) (lf 8043744278822639026216) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057755) (lf 860278798225293332) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 1098953083654373384) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 1098959680723877908) (lf 10000375941)) (node (lf 1318945) (lf 6715371531134182948888) (lf 1318945) (lf 1318945)) (node (lf 1548445) (lf 7822284280641524072506) (lf 1548445) (lf 1548445)) (node (lf 16040911047) (lf 1098983323579875366) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957195) (lf 3391821) (lf 127550328799268) (lf 1140957195)) (node (lf 57727649128485) (lf 9298239960631389061144) (lf 57727649128485) (lf 57727649128485)) (node (lf 129206509461643) (lf 9150593980134220103758) (lf 129206509461643) (lf 129206509461643)) (node (lf 111225898279995991730552880) (lf 990896933999181884) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1237139) (lf 3383707) (lf 990899676335603760) (lf 1237139)) (node (lf 11216124835161333678120) (lf 9150666010240467468316) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5704818709) (lf 909832137216704520) (lf 5704818709) (lf 5704818709)) (node (lf 136905775554793) (lf 7453115184498247565320) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 7822239221555506102288) (lf 990902974870585418) (lf 6107144219)) (node (lf 66524279021593) (lf 7084369475098456277038) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890978005) (lf 891817739512496148) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105535) (lf 1044912086343516172) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 990873288056635412) (lf 11208351879)) (node (lf 12953329817) (lf 7895990173451506008088) (lf 12953329817) (lf 12953329817)) (node (lf 96716463925156082222497824) (lf 9298167921729048674362) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175145191) (lf 108864469516336) (lf 16175145191) (lf 16175145191))) (node (node (lf 3154239495) (lf 3359067) (lf 828753596270444582) (lf 3154239495)) (node (lf 127554691580040) (lf 7600842270470639566876) (lf 127554691580040) (lf 127554691580040)) (node (lf 6241689613) (lf 8265123247394833252438) (lf 6241689613) (lf 6241689613)) (node (lf 16846315699) (lf 1044957722250641476) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 6420151563962208682000) (lf 8560172053591711318066) (lf 14295408787)) (node (lf 133603213598867) (lf 8264961092519480180776) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653250196) (lf 105012755988492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615675) (lf 74772159692808) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 7896071233846752313360) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416524441) (lf 7822284274044454305838) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 105014500835364) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 6936804511016068513804) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 84122371432583) (lf 3408183) (lf 1098971775351734308) (lf 84122371432583)) (node (lf 30239724216359) (lf 9297996766251510611992) (lf 30239724216359) (lf 30239724216359)) (node (lf 14228693124) (lf 9298113881832055013440) (lf 14228693124) (lf 14228693124)) (node (lf 16040943819) (lf 882810542271004722) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 3178857) (lf 7231925411090868355114) (lf 44533509398543)) (node (lf 102816082649227) (lf 9150422815860589019164) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 9298276029010826690656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576213) (lf 1099000917913403462) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282175639) (lf 7600761199080276983824) (lf 8560199078488010473528) (lf 12282175639)) (node (lf 134153036562580) (lf 8855301938875533361192) (lf 134153036562580) (lf 134153036562580)) (node (lf 1549291054145634328) (lf 909804096918732812) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727329235005) (lf 1044909887320358920) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 8855391997673941401616) (lf 121506572181645) (lf 121506572181645)) (node (lf 102816351084699) (lf 8855401021365870575662) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 111063492804644) (lf 140752589668512) (lf 140752589668512)) (node (lf 9482761497348356702400) (lf 8560172032700990390284) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 9002920912068589207564) (lf 286725)) (node (lf 8117414157133615939724) (lf 8855401004873196158992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150619963546) (lf 9150593962542034059310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 14965932068) (lf 876647) (lf 876647))) (node (node (lf 11342520455) (lf 3277113) (lf 108856349163556) (lf 11342520455)) (node (lf 88859811120682653817520134) (lf 8265006119719660945432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 9298122889031309770816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980517099) (lf 909832140035276850) (lf 16980517099) (lf 16980517099))) (node (node (lf 44533509398537) (lf 3375473) (lf 846770193803214890) (lf 44533509398537)) (node (lf 1548429) (lf 8043645193033766928412) (lf 1548429) (lf 1548429)) (node (lf 53331750412305) (lf 12818571300) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114389) (lf 990902975072010314) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642887) (lf 9297861653864642740240) (lf 7453367414664683094076) (lf 14429642887)) (node (lf 93694038668630720082395158) (lf 8043708250025619996712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765696389844770185242) (lf 990896930777956364) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 14020088513050675216444) (lf 8560117987306438590472) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 9002758786880050085908) (lf 2483101701)) (node (lf 1826977) (lf 6862891440528599253016) (lf 1826977) (lf 1826977)) (node (lf 12685107357) (lf 8265069186607118663734) (lf 12685107357) (lf 12685107357)) (node (lf 7449944167) (lf 882810541465698342) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3195205) (lf 103359462211620) (lf 9597722763)) (node (lf 31338833174565) (lf 8043744270026546003992) (lf 31338833174565) (lf 31338833174565)) (node (lf 127556637982856) (lf 9298113889528636407886) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943791) (lf 105015709139000) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 3539321) (lf 1044936275599491120) (lf 1204243)) (node (lf 35737416622121) (lf 9298113862040845713436) (lf 35737416622121) (lf 35737416622121)) (node (lf 16309248147) (lf 105012487651336) (lf 16309248147) (lf 16309248147)) (node (lf 2039929) (lf 1098999263142862940) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 7600842263873569800208) (lf 8117477227315245695044) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 8265123222106065813544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 122605479002132) (lf 6241869853) (lf 6241869853)) (node (lf 1056831) (lf 666609713886167052) (lf 1056831) (lf 1056831)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 8117396136133673811988) (lf 1006706695)) (node (lf 2214797329) (lf 7895963151853741735960) (lf 2214797329) (lf 2214797329)) (node (lf 532543) (lf 9150449853951027707962) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 1004411579963850794) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940491) (lf 3359055) (lf 801731996492890150) (lf 9731940491)) (node (lf 57728186064937) (lf 7084306414808068325404) (lf 57728186064937) (lf 57728186064937)) (node (lf 128657491845258) (lf 8043744303011894837332) (lf 128657491845258) (lf 128657491845258)) (node (lf 1990771) (lf 909834889686761540) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 837748699420712976) (lf 990902974870536240) (lf 46731190542357)) (node (lf 11289668611578869858322) (lf 7084333443002902364200) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327135043605) (lf 122604673957896) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 6789068426640514777096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 9297978747454954586128) (lf 1099005860212703312) (lf 14698127515)) (node (lf 12953526455) (lf 8855256906177794457646) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766813) (lf 1004413777510744084) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 8560036924712169029644) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 9003056024455457079316) (lf 7305658333200028598407)) (node (lf 8265006124671490523280) (lf 9297942723055982067736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 869299194305118368) (lf 7896134310629814681664) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145129) (lf 12818448432) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892722831) (lf 3318163) (lf 8560172046994641551398) (lf 13892722831)) (node (lf 32438747488267) (lf 8855220867485170778140) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523139655) (lf 9150593984532266614870) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867093) (lf 909835982755938374) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295441557) (lf 7822104113566684741648) (lf 846777890384609336) (lf 14295441557)) (node (lf 12685041813) (lf 7822257249148155150376) (lf 12685041813) (lf 12685041813)) (node (lf 6510272597) (lf 105012756086796) (lf 6510272597) (lf 6510272597)) (node (lf 16980599003) (lf 747672310303211528) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 9298023783451228373008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136901614182553) (lf 9298023799943902789678) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827035) (lf 105015306240036) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 8560117989505461846028) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 8560280119092047478796) (lf 155659)) (node (lf 270351) (lf 8855419019271705673744) (lf 270351) (lf 270351)) (node (lf 68723839311931) (lf 9298276001523035996206) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 127556167467044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268778629) (lf 3506491) (lf 127550328537124) (lf 10268778629)) (node (lf 100616656707719) (lf 7822347312344609701912) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503909063) (lf 9298140903429819285568) (lf 15503909063) (lf 15503909063)) (node (lf 16913400042) (lf 990889780932476978) (lf 16913400042) (lf 16913400042))) (node (node (lf 82209907429028706310520840) (lf 3482023) (lf 990885382684540970) (lf 82209907429028706310520840)) (node (lf 26941189349391) (lf 9298023790048298139676) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965201) (lf 127556167467103) (lf 7583965201) (lf 7583965201)) (node (lf 8121147447) (lf 1044957722653294666) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910037) (lf 7084306408210998558736) (lf 9002893916859104002108) (lf 1677910037)) (node (lf 101717107957927) (lf 9298086847040151207976) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853147) (lf 1044957718492545036) (lf 14832853147) (lf 14832853147)) (node (lf 17249050869) (lf 8560136001704948105224) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630618117) (lf 3473689) (lf 8560054943508725055508) (lf 4630618117)) (node (lf 1826971) (lf 7895909108658213191704) (lf 1826971) (lf 1826971)) (node (lf 139100906021021) (lf 9298113876334496874550) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927751) (lf 909832139229970470) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3162439) (lf 107757508788260) (lf 11476787339)) (node (lf 26940786663433) (lf 8265123213309972791320) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107553867) (lf 9150548944137946316878) (lf 6107553867) (lf 6107553867)) (node (lf 8855513644349823500462) (lf 1098983324787834936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422740499) (lf 3391869) (lf 909830483788398640) (lf 3422740499)) (node (lf 62126769446959) (lf 9150548916650155622428) (lf 62126769446959) (lf 62126769446959)) (node (lf 133055538430098) (lf 1004403881100640264) (lf 133055538430098) (lf 133055538430098)) (node (lf 8658034805) (lf 5460866824533992112136) (lf 8658034805) (lf 8658034805))) (node (node (lf 828750302635278484) (lf 8264925050528321617936) (lf 1044942872669454404) (lf 828750302635278484)) (node (lf 66524816023607) (lf 8855446054063609479208) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 828743701672427540) (lf 8389402717) (lf 8389402717)) (node (lf 974943) (lf 9002677717688710758412) (lf 974943) (lf 974943)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 846758099175309332) (lf 2617368583)) (node (lf 6509830161) (lf 9150341748868272947224) (lf 6509830161) (lf 6509830161)) (node (lf 1581247) (lf 8265096210403906191418) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 105015306240048) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10537279629) (lf 3539279) (lf 91264834207782) (lf 10537279629)) (node (lf 89464347826477860678565896) (lf 8264898035527627112476) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436432397) (lf 9298122900026426048596) (lf 5436432397) (lf 5436432397)) (node (lf 16577896691) (lf 107758515519556) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 864793387533336634) (lf 127550328799280) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 8855220874082240544808) (lf 12550856883) (lf 12550856883)) (node (lf 16443416773) (lf 1044940126038065160) (lf 16443416773) (lf 16443416773)) (node (lf 1153058410315284664) (lf 9002677715489687502856) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 7896044212248988041232) (lf 14698111115) (lf 14698111115)) (node (lf 136902151184567) (lf 7600896323561772761134) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053717661) (lf 990896931314827284) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 846753699786522636) (lf 1958079) (lf 1958079)))) (node (node (node (lf 22541666230281) (lf 3244337) (lf 909818389160312868) (lf 22541666230281)) (node (lf 417827) (lf 8855256894083166552088) (lf 417827) (lf 417827)) (node (lf 1153027620231119008) (lf 9150512907644345892928) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960491) (lf 120952655151152) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706439) (lf 3473761) (lf 8560199068592405823526) (lf 13892706439)) (node (lf 10994736881380117200906) (lf 7822239228152575868956) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 9298276023513268551766) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681428) (lf 122608834707526) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7822122132367603810436) (lf 8855121781696298680336) (lf 7453367412465659838520) (lf 7822122132367603810436)) (node (lf 16443220153) (lf 9150422822457658785832) (lf 16443220153) (lf 16443220153)) (node (lf 6510272537) (lf 846753702135431180) (lf 6510272537) (lf 6510272537)) (node (lf 16846250203) (lf 765686706665242632) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230797) (lf 8265069165716397735952) (lf 121506572230797) (lf 121506572230797)) (node (lf 67624059232307) (lf 8265069182209072152622) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321745) (lf 105015977410596) (lf 6510321745) (lf 6510321745)) (node (lf 17249050817) (lf 7453331359479384997900) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 846758097832935444) (lf 1204357)) (node (lf 778263) (lf 9150593946049359642640) (lf 778263) (lf 778263)) (node (lf 1423205656265465914) (lf 9150422830154240180278) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16242262246) (lf 1004396186532397094) (lf 16242262246) (lf 16242262246))) (node (node (lf 11342585993) (lf 3350935) (lf 882806686598234148) (lf 11342585993)) (node (lf 127005875298439) (lf 8855364980474223640600) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575865442438) (lf 9150666030031676768320) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584211023) (lf 1099000916571226162) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3195253) (lf 891810587452260400) (lf 79724190736521)) (node (lf 91277957943850287122137102) (lf 8265069172313467502620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309215445) (lf 666607518017028104) (lf 16309215445) (lf 16309215445)) (node (lf 16712130775) (lf 120952655151184) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410069) (lf 8043537100045640073232) (lf 9002920938456868274236) (lf 3825410069)) (node (lf 135802102669479) (lf 8855392010868080934952) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 105013292859412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549821) (lf 8117477194329896861704) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 882786895388868628) (lf 9463472261)) (node (lf 1564815) (lf 9150287705672744402968) (lf 1564815) (lf 1564815)) (node (lf 12953559197) (lf 9150666024534118629430) (lf 12953559197) (lf 12953559197)) (node (lf 16577798375) (lf 990896932522786854) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3342663) (lf 1044946171204288548) (lf 13624500363)) (node (lf 57727112241161) (lf 9150593950447406153752) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 9150566958536455831630) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323209264) (lf 891817742196850748) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 12013707411) (lf 3506557) (lf 1098981670956531760) (lf 12013707411)) (node (lf 62125695639569) (lf 8855446047466539712540) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852499029) (lf 1004410478170505224) (lf 7852499029) (lf 7852499029)) (node (lf 8658034793) (lf 6789032397843495747592) (lf 8658034793) (lf 8658034793))) (node (node (lf 1269787) (lf 6863008529720864587792) (lf 9003056050843736145988) (lf 1269787)) (node (lf 35737953443865) (lf 9298239969427482083368) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820701) (lf 882810540257738772) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 882782497342259212) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 8560172037099036901396) (lf 10134560903)) (node (lf 12953329821) (lf 7084333434206809341976) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 8265105217603160948794) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044840) (lf 107764957872176) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3154255887) (lf 3227993) (lf 6936804525309719674918) (lf 3154255887)) (node (lf 128105521160329) (lf 6715398554930970476572) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241787973) (lf 9298167936022699835476) (lf 6241787973) (lf 6241787973)) (node (lf 2023667) (lf 1004423676336767044) (lf 2023667) (lf 2023667))) (node (node (lf 117108257235091) (lf 1117015860944044099) (lf 1099005860212703280) (lf 117108257235091)) (node (lf 16308986035) (lf 7084369471799921393704) (lf 16308986035) (lf 16308986035)) (node (lf 121510330671253) (lf 860268902083624972) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 828737101985251336) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 9297996761853464100880) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526441) (lf 9150422825756193669166) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703452) (lf 1044916484390510612) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067569) (lf 990868890009862156) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9740061028098481635332) (lf 3277107) (lf 93461709930532) (lf 9740061028098481635332)) (node (lf 10773348921001831055364) (lf 8264979098121896673304) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 2056427) (lf 134148203995184) (lf 2056427) (lf 2056427))) (node (node (lf 9346855575561) (lf 3162467) (lf 9003001991155533185062) (lf 9346855575561)) (node (lf 15772016811) (lf 7822257242551085383708) (lf 15772016811) (lf 15772016811)) (node (lf 999912930287337614) (lf 9298276025712291807322) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 1044943978019749958) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 6715317483540607893520) (lf 9002893914660080746552) (lf 5838921751)) (node (lf 134153036562610) (lf 7896071247040891846696) (lf 134153036562610) (lf 134153036562610)) (node (lf 8120868889) (lf 891789698409218060) (lf 8120868889) (lf 8120868889)) (node (lf 2072701) (lf 882780298319101960) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 7896161305839299887120) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 8855392014166615818286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958095008) (lf 122608700391460) (lf 123709958095008) (lf 123709958095008)) (node (lf 17248952545) (lf 7453367388276404027404) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 80273610948740) (lf 3490065) (lf 1044916484390027284) (lf 80273610948740)) (node (lf 1319067) (lf 9298275985030361579536) (lf 1319067) (lf 1319067)) (node (lf 12953559227) (lf 8855301946572114755638) (lf 12953559227) (lf 12953559227)) (node (lf 7852564549) (lf 1004400584578973734) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3506497) (lf 990893079265738788) (lf 2885787659)) (node (lf 1035927981128999046) (lf 8265096191712208519192) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15637979273) (lf 8043735292514105196622) (lf 15637979273) (lf 15637979273)) (node (lf 16175194343) (lf 882806688410271800) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724123619464) (lf 3252619) (lf 846777889042399280) (lf 79724123619464)) (node (lf 855780147877691534) (lf 8043735265026314502172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309198995) (lf 122604673597448) (lf 16309198995) (lf 16309198995)) (node (lf 16577781975) (lf 127558314950736) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 9297915697060171284496) (lf 8560280145480326545468) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 8265105207707556298792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1004393986301149204) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 8560280116893024223240) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 6936804515414115024916) (lf 13221601413)) (node (lf 2214830105) (lf 6862945483724127797272) (lf 2214830105) (lf 2214830105)) (node (lf 2072765) (lf 7896071256936496496698) (lf 2072765) (lf 2072765)) (node (lf 16040911015) (lf 1099000915765919782) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946263563) (lf 3440973) (lf 134148203872292) (lf 1946263563)) (node (lf 31338833158153) (lf 9298275989428408090648) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314768011) (lf 9298167932724164952142) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161131920359472) (lf 990895278490615868) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12013756563) (lf 3408255) (lf 1044942872669356080) (lf 12013756563)) (node (lf 11216124826914795094032) (lf 9298239962830412316700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7852433429) (lf 909801897895477256) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554745) (lf 8117197971152999383048) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107389979) (lf 7896026197850478526480) (lf 1098989367538090058) (lf 6107389979)) (node (lf 11511056563710617518104) (lf 7600878309163263246382) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 139103322218715) (lf 891794096455729172) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 1098955282677268492) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355835527) (lf 3195179) (lf 1044916484390387732) (lf 13355835527)) (node (lf 15100813465) (lf 8043564126041450856472) (lf 15100813465) (lf 15100813465)) (node (lf 96718788228421268288241712) (lf 9150666026733141884986) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16712016103) (lf 122608834625584) (lf 16712016103) (lf 16712016103))) (node (node (lf 5301985295) (lf 3391835) (lf 8560118003799113007142) (lf 5301985295)) (node (lf 1044936279962468488) (lf 7822203199355556839452) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1495245659191197764) (lf 8855419057754612645974) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 1990835) (lf 1098986074036666436) (lf 1990835) (lf 1990835))) (node (node (lf 86321931657349) (lf 6715299469142098378768) (lf 990889780731052082) (lf 86321931657349)) (node (lf 1089973376620322962) (lf 8855256902879259574312) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 76972189581324) (lf 1761367) (lf 1761367)) (node (lf 8255332411) (lf 990866690986508296) (lf 8255332411) (lf 8255332411))) (node (node (lf 51131384569869) (lf 8043645186436697161744) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 7896071250339426730030) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 122606686879780) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 7231952416195958210572) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 92918464454791) (lf 3424567) (lf 97859890708516) (lf 92918464454791)) (node (lf 30239724199943) (lf 7600923333064909127704) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 8043744292016778559552) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1004410480989077554) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 3211625) (lf 8117369126630537445418) (lf 26939175837705)) (node (lf 1053944579064422538) (lf 9297996768450533867548) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6510223439) (lf 9298276037806919712880) (lf 6510223439) (lf 6510223439)) (node (lf 16980549875) (lf 111063492853834) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429659287) (lf 7822122127965194256400) (lf 990893079265935416) (lf 14429659287)) (node (lf 1499191) (lf 9150449844055423057960) (lf 1499191) (lf 1499191)) (node (lf 1549304248956256280) (lf 1004413776973873164) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 14020102025499227619420) (lf 1098953083654111240) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121508719730837) (lf 9150539902853831098384) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001260109995) (lf 9150548926545760272430) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 111057050353700) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 9002893890470824935436) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p41655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x216a97ec17f25fa06b243fc92310fd4836906834aa673096c09153378de211e4455891aa66b04b497c533384ae11b2998c25d08d94cbe414891a8d0f1a1c30b532d80b20194253532b80ca191424b47638ed21d8c1af532981da03a400f447988e211e2993c4530e3205f41d145f98b9217e2992d03b226607647eb51d7839a475a991c7670b8e1e72990c45501ca485a98fc17f25fd4c76121840d0376079298dc24511ea079441dc8a310754c6604a931784b606aa98ac76908054c4e2b9856919014c462b98569173d4c3e2bb85730ad22aa2986c69f0d3a185a985c45302fa0e7a490c92312413d267a4930b14820ebc51e530b87760ed45ab4f49877a0ecc1dc8a689e5f3d2498581dd03be3cba985cf4d03b23cfa984c63b0cd53d267a48f3903b63e32983c059260b00e404d53038c2e19ac92e923ca5f311c4019814d255a11e2976c6df25f14bae97692eaa603070c0648200a5ff17a438f848f0ac94bf62f491e925c61c7c2b252fb84be06ba97cc1430a594bde0608970a5eb2a2c2068a7aa5e7179412f87ed0bf110162288404a5e3087c11481aaa5df097c2fc4867912e219a976d2ed076e0eb45b052ed96fe0ec461052eb94e2293c1d58a8aa5d304e429752e7a5be4b8a972c01b01354b8e02c829ea5c3179c2f48528a5bf190c31f87d0a5bb0bcc201434b84de0d2a96dc25303554b6622c89e5192e314e1988be4964b2c94629840d18f54b5e09c852ca5ab1da4202523d8fd648f2969c7ef08d54b46315804d0caa01dc480881591ce2052967c63b053522e6227825d086a11aa434c8b910d14b3606b8316880f114420352cb88a21da420352c9838a081a963c255019e0482192c45506494b16227825708cd4b0e30d8654a5830c8495fc6ab0d4e185a2fec7f70bf911be3fd846ea57b186c23c51a789b6136426791a6a5774aec7b981011f994aee08281071e6d4ae681981951ee54ade3df87b50ea54ad610f822903594ace13680a505dd22ae47388aaa563087c11481b2a55f486c0a6482991ce20a2956c8ad1057225c41551e98c8a47a2955c63b24b913e62f280e709f14aa622787fb04ca11aa8f2c5110fc61a648f252a78ff64a96132846ca5471a64226833101ae0c52950c7d70eb616943c286bb121324bc4988908a53f0394090529d88764a6e3f7846ca5331f6c23052978bba1f8c28885f0a52b098423651d1819e03248e8805d003d4a4e42e8848a1fb440c1c790fca5231b2c29f812d029a0d2c947c12510454a3692e87e90fa14a2e2f585e9092d496e131925aa5031fec94052898e821d243e85287832a14fc0a64871814a0bb2092c92910e1047e0928223023d4a160ca9036a5070cac19a89a4a503179413285fca4ff096c93ec0e7023949ee15d82af20d906d684282a9219906c60d88221036949e60b3855ca4ef050c298438988960e2293ac755114d49062239240a4e7017c0788496a4e3007c8f6835b074549be05684c2a4db17a48f7801f038208ea935c89924d324f44345267844a08dc08e526591d620ce4988832a4c70974930c17f0365497e45c88c6a4bb1d943b18616a4b703940915259a116433c1548f78a4af02b426252558d0213043b58616a4a7113c23752518e8e19aa927c69906561af2926c69904fa0c5a905c5eb01e2482a925c0ad098d4926072811ea48f177412892410be2491644f88f191e623c2921c261024549061288464a47f11443b8923d8d3a1f4291dc5e708a21dcc3e852398cbe1d2a105c7030f390826104821f041548de2a3812d029d09de30e8276a46b18cc0298486a467096c0d95231855248be13a922d80ea20464258755925620423a8c7550f6e1d42915c2c304e948a615e827484f309a413c522784a606ba912c72303120e8a911c1a3033a08ea910c6c30d821f4290fc62104f148760a7921b909e209e4828826a4331cf43a187d0a42f1a8c1924683844e1f4428b86830c2d48562f285fca42702b433c84c50bd613ec3dc87c10d821e7434752118c760b4c1ca8061053d202634280b70989200e30c8811102a200c404891712021bc43048654a41f1dc42014133826a04cc11d520d90e224a448a520b8d5a13e2904c4550d5a0c92903c455064548162f586ad09f947460f681f3019208ec09980d3003e07b40f991d0a40717ac27c48b591ce22d2900c499228522e649e8906915f24a445c4801900222ba003c007000218b414248c1921e230242ec92910b947fe0bf823a8013002400091fd8c56121247fc65510ef200c47f46eb8caa18243754805900a21da439c7310ca9215e42b892b10e547ee4958856a3f3156c23e431f88aa0c7a8fbc8571256217a42ac92910a947d643a8861923e21828f9c62d0ca947c6477881d921e20728f7c183030e007a8f6c1850302007a8f5c17b02f2007a236c44f08d947a6032829ea3cf222449e892c88c7111c23151e591de2036406890d0d7501fe03f808b003d478e3de87b905ea0c8a8f0c5750ae6159c55651df93fe27ec2b689f6a3bb08841148206a3b7476c8b984d322f5476e26a84dd22dd4766111822b040d09d61348274a3af1ef43da82f9080d47563de87b5038a10128e9c05d23a3018411d51cf865e0ce44d951cd807e11f27d2d1cd239e008c0138fa4a39f47347a0802d1e5d4736012802b00623cc28e5c25108c1) (ReplayFast.packedGroup 6 0x4ed423c53ff844648529fed3cb05e611b410f822327894fee3e0939282a7054c10053f98ff24a5203fc07f038204cc10053638fda4d8a936c0cb24d94fde172929b83764a6a9fac699128a21a435d41c38382070c00f53c182fe159294dc41127812316130929a9043208446248c991be2322483c9070d754fce0e292caa7e318e430b53ef9fae3f442688fd2a7db1c6c3e853eb895e4fa634d84eaa7cf1db420286d98db21f429f2c25727c71fe423643158d360c529f0c65527bf21dc42553dd8f720c929e3c1c5278d4f6e9ed84dd09aa44e29edd13d09a6451a9ecc771080d4f5e12981b2a50f035c34c9286a7ab0bcc9c9822b25954f4e0dd840d03cd4f4620987db08c54f3e12093cd274310449d053cd8b661f642f853cb85e61ed43dc8407279308ac9c951e5866247929e3c2f3278b4e4c3e08406a78706ec9e0c75d07f147fe2f491fea77b1f6c9de53bf8ff21b129dec46327771e149dcc9191135057e0af8153003d1a5634a92c2a6871f8c9a19296a6d71f949b553b784264e629dac85311594ece3b084af0b11022e04580cd023d4ec68f683a4a75f025c08f53ad81be13b29d5c6670d894ea612e83e324a54e9e183811ea74b0334063801ea747165c28a85d8a74306ec2d9824511d620cc06081e68127024c12d811aa73f144419c935ea73b05f41d1539b807a034a9ccc46326ce0442204c76d08114e5e0718122881307241ae8408a72b03949c9c2f3240d4dae9b59391a6ae1aea9c7c7d70b7606f43ad84af0f0a4dc42c4538d8f0a20ee41d8938a717039c0915389837e16229c3d1eb03594e1607292c6a707088c11881aca70305f41d2537f8916185a9bec05905394dee9a185f0a6f318ec14e537784b248529bac1c70b2d4dce115811ca6e3225c49b527f812a49fa9b7c14703c91e8e24484fb0d7f1f1c2b246b98d7e1e8c35c536d848a17c29b5c24326d31f942315367903e227a9b2c0e5240d4d8e2e69350a6c303949a5535f8fce118c922d2450be14d760be81aea6b744f426c8fd6a4cb079c93285f0a6b31d9c2cb53579142244a9aac25f24294d4e1319214a6a309642fd534f8be223c64788910a69b0394179934b8d46481a9a4c6ad240d0c5e34d8316a68f134c8575345846206ca9a1c785123223aa9a0d29723e2044a975c2b7211d11be227846ea5bb095c92952cd80aa015c11d52c18c7219aa95ec25d24a54a660a281aaa523087447c528782221aec4108912a5071a8427d527b8032026a938c61f266d49362448564a48f1a84362523da10a187c848523980664cda91bc6a3064148c644888f4a3a300f48e8522988a649c2375c6190dd5487e22a92c0a3fb09bc94851cb804e48c20dad27b03693d260129286928b0cac9264943888e491a2fcc5e50bf1250601492bc8ecb1d9491e493f889a4b3249ec45525b924c67a492ea925f0cdc941492b888e4a62438c67310e124a623991fc923f00c490f490f8c4209e213bc26904ed23ce019923691cf1c5491c420b8fd2082a471c61d24510d1e137834684e309a41384465888e119218ac44d06290bae13682ea85df09b417742f184da0bc2176c26d05d912de23a84b68be317742f8448188e61202243c473090d0e2e225838a850f09ac143428384d60a0a142c26b05090c5e2268316871b112c1c6438788960e1a18cc44d063109ce134827285d309b4174434d84de0d321a4c26f0691228e22391ca88c3111c230445f888e117a22ec44708b9120e2398482890b11cc24245858bbe16122c4c5df0b1113ae2f184ea8b07177c2c1484191462102450c8a31141224645188909107228c44148219146208210ec8f3043920e64798838918723cc46148cd91e6233244bc8f311c5207e479881e8023225c0084895912e2252429c89710a5205e44b881690f3225c43c480791ce201a40cc8e710312436487890c9197243c4654919926224ba46fc93111bd22f649888bc911724c444548f7927a23da405c93d1015237649e88dc918f24f44634889927a222243dc93d10f52416482891891b3241446c4893920a224a443c905110d234648f88d090df247c43748d592562352442c92b110921b6495886c908f24a442347ff92521ffa3d9c9410f6524ee4a287b291f724fc3d948f992861eca47bc93b0f65183e47c860e908f23dc307484591f6183a10ec8450439210e421821c9083211c10e483d90820872405c83d043900464058010900f201c00847ff8ffe004299fc0410aae11f21fbc44907ed0fe622483f88b0f177c2c344ed8bc613b298ac451262917f62f285fca5a7113c969446f84ca11ba977c5e525dd4b5622892d491730f6445c5297849e4a5a920c7e724814ace33992b2a53f098494f52778dbe49da91ac4732469485e22a9216a41f1144907432188aa0c8227ec5eb09f913de2f584f689eb17ac27a44fb8bd613ea1d0c45307410e9622983a4874f114c1d3440988a21022201c4510805100622884008acb17a42b2439f88a60e7a1d1c4530745478e07491e288d3113c234446b889e11aa233c44f08cd165e2f385968bef17942fb45f58bca17d22fdc5e50bf54c9e1ea9326a53b095c94e522588a648928fcc04123f14cf635186c4924740540ca8f54905b248c416432385320a7c31f8322a67747a414f863b094d20fe41f821ca55b4ab423c485b9246)) (q (ReplayFast.packedGroup 6 0x548471e8ddd082e00c413c884f110e214441495250a6614f4713951502924734a96552f8da61c2aa8ac1950a7a5452a96cd610a66105c6ee814703b238941b78e210a7a389c369870b0e4e0f14a95c2bf093e3482a93d5211c7a377420b803104f221444149525029a053ca93952b1ac20764712836f032e3882a95cddd04f22144455952908f2389aa94c5552399549e2dd8e36a8a31b2ca288e1caa4b04b4a8e8e1caa43377420b803104f2213c482885110525484a8e8e1d025a1b2c29f8ddd0062114c22786f1029a1c9c0c683e905ae548e0ca8d20aa431b8420b814506f25476228845323eb050c8fa55178cf21a3aa28c45108a61b1c0a1835e882f3674a8e841706ce38741b98e3d0d963774310836d1c4209e44278905110e51443788533060e10f470c82b9078a0634a8b80392a3f04e40b755179c32388416c9516a8a3105c1b98e3d06da1cd47104417882e514470e551d9bba009c01a9515aa3e3482a28c45108a604dc8fac6df06bd105e2288455082e0c1433d8d6105fe02dc8fa8e2ea7e3134c71351f589aa134ca8a8e36882f3894a288ddd046e38541f683092a3a127c7138623006a09e4424884f10ba049444992b305de105c717800f0eee19e492b834d0d1e1b1c9f892828007000c00282ef23ea0d32a8ec3ed1bba180433686731c5e02b4263951d04f200d4a8fc49f1c4d54764278893082a105c2dd858b1c6d5146a288e18aa37325c1da8c1ea8a3377469080271c4a34242288237088a08942298455089e0aec138884d10de546c6b0811b01fe263c4e489b9134a0d0416c83ef0d320f741ef896313ca1c3ca4987dd28a1546e6ee8d21004e0aec138884f1126212442e8e25046e089401e83051c2a0fb420a92b303aa38bc056812301a55466997814caa2f358411b8225089e348408d80ff058a263aa8ad33f1c4d544e9018496aa2301ec0808e32aa1f053490d8276aa1b18ac0268486aa1702640d955098062541e0a6921b04e954163de87cb0ea5540e31592c2aa031ef43e5874ea9ff09e43788905109d53f601d847ca9f71b2c37854f9857a3862a7bc2bb1c3153d636992e8a9e71ef43e5874aa9e30f840b381aea9df114c22a94ed80b20a62a2dc69928b553ae224875d11ed53a643d88988db31b7436c54e78eba1e12a72c35929c71b4c1bc5439803e4ca4a1c54e1806209c2a6fc0c10482079aa6ec6fd257d536e903832505ee0a3430b54d984be05fc2fd94d78f6e1592a6ac7b92429534e90a94d18446480aa67c67b0d1d533606f93e8a6ff480c27d84b926fd532e0bf81aca993097423354c7804e0afc31094c580ee530e4088274a9831fa4381874ea97f1fcc3a754bd81c2038c00f54bb811201f400f54b9a6ce1192a5bc1bb0eba0fdaa5ac42d259552ce39083a6a963166c25784ff237952be21b846ca9030984072929f2902481a446c87f111952b63db9498a95716eca1e529f860a4a7aa54cabf287a29ea3d9c6b5121a1ecaa53c2612921529615f908ea947188c23c54a187b61fd4929543d882250f2a4fd49f2942428415d9126a9430b241619080a93f3dcc7c382bd1ead527621893f8a9371d749bd5499a3da007c1a883a2a9031ee4a40549786aa1012a4ad1ef0ac9168e2d485a319ad524e1da81730e1e0e2aa48c43108cd523e2b88577199150ce3ad9432a91b167451c548b8eb64dea09ec141027a08eaa44cb6d176e4f0c5684b358b5e16c42cd8b34a90f16bc2d88a38a90b4e740be8367035d520e2d785b10b562c9aa40c43108d931663ae875b18b151fe21a88c4a8fb07142138200a8f709642e585f6a8f351e450b84ff13e551e62868503197951de2e085faa81b03bc350940ca8eb071420354738eda1dc430b5471994a141c4ff546f93ca141c637546d8d5a03c427d546b8936126416e54698936126417154679116226a9f9c097024510be21793f2a7131d849c45465a8ca285c2858a1aa8cb14342878cf8a547093495187e524d22264232480d8b761f5c122850b279a20349bd546384821f5c0609286920f23dc48354618182090428693cd022347c408841e182ee1c4410e88810711059607682930649055e0ab8165003d03e60dd8449048251840f080f901fe20f4416819aa8c320d4418882d101603ec0cd544b8d5a512aa2fc231074d4d0e3ae9342a8bb1d6c3c2545b86621aeaa2cd43f03c92ce62d785bb1671515e0c0839ea8ab232c477545383121592a28c8831275513e06c80d717e54dee3ec937aa89b4ca4192544b81e20c92467c841119d51260bb87112521511e0e5823aa88b1ed43dc94438b2e08ac901542d8f6e1ee4a1654419076079aa1fc839111d50f60dd875d271a079a406c8ef0f562032a1dc83b0f0550e617a9206a86f05fc92654358892222440583f702e20d0c1d15433837a161aa18c22b0b2d50be1448321063e1f1ca14542d851250ae192942984620e929fec41f27f94d260789348a3b308248ec8207023a00e404081c2a84f09642fe54258ee20bec20353e788a24f9aa11c039259a007aa10d2cd0135507e1158122a83b098c2fe541b8b7644caa0cd1e90951505e0e385c1040d4d7e128935ea82b0384090541383a21012a08c263281f1fb490a540d891a13eaa05c489094150267cd8f5d05563d9aa03c14703c55016231940383ce500641c889ea76b) (q (ReplayFast.packedGroup 6 0x35ee71984510f9e08dc229845509f6367423e8013002a005c0108041007600fc14c82a105461844309866105fe13141af8d7b099e370c7728e491a7a37f4743847304da027c026812d1b9e53826bdcd8d1aae35d46b48d7b1a2235746b2847304de04b402680a504ee373e40388509b3b38cc228845308aa36742a88dcf0a9e3894967863b05a60a8400c801b098a1854713c35f06f1373e2a887bd044a15242fd8dcf099a389c719854f1c4938ce22984551c5f191403282a09c4f370c1198237044a127c0d68d3d024639842f78195020e25b2712c7bd044a48546ce87cb0e9612a4a77809705a251e4710ce210e721cd47954e219d5a1cc47574dcf9e0a38846e78d9d046608dc112849f093206b46a48ef1024639b40ca84e7020e2592710c4531c4247a4a7784a89c4308dc11293f31e461ef411285fb1b3a1f2c7108d4905a21d4c754873928f13886791822d0f8a165c3de82250bf61f3c3628e6d020e1acc4f88a152962283a70ec6630e9536763e7823708a6115427d848b091a0a82690c6792495036e06d8d9d1a42389c70ac0410aa211f26b0c01901a534866908e3709ae38ca690cd211c4e38cc26c84cb1ac238bc6eec6790dd9348606d933f1b3925460cc807689034ed413c40dd8c56120206dc0db01ba53e2376c58b2495037606d80dd2a4a1bb46ee803112a221444148149102a036c29987bd0f9614f471395290da635840ec8e2506de1e64710870b0ea6127c69082bf2a211bb606d85330a7a065471394fd1a41036ea9289511092049442789051bba00c44288829029e053470a80db0dda38f206dc0db0486514437986f108261f6c1dd8e2508c2388444e836110fe3874a49834a8ddb377401895250dda38dc4a88851105205340a780db08a21e540cb8e2106de389420684130a96315271dc6c7069938566ee80312a4a25444288829029a188c30e8e271c76127ca9149519bba00c413c86230c3a389c71d849f29ed1bb66ee82690dda38f448f8ddd2a4a00c44a888508ddb54946ee80310dda3484a7b88511052053c0a681dd03263852a7bcd211bba53dca704e159c4a0dbc71046ed9bba00c43768e270c46385442882789c2b3774a92803112a320a4a93814e8ddb153ca7e44178c56211a06dc6ed1c4a0c1c4a88e272a56036c2aa8e151c79036e4a88e271ac2377406d8e3b0c3a105c018827910a2205423e803b1a420b0c0ca9510aa5735843768e251bba036c71d861d082e00c413c8851105254940a28225045a113c71b820303b6053c21f85b5161d53e629f8e3ca7e3162c2e84e198e6214fc3784e15a8a2377406d8e3b0c3a105c0188279109e241429987310de125466b086ed1c4a10f44a880db1c76377470c82bd087e187420b803104f2213443784d31c5e19e406083410d621a3a684c54708f1254606d8e3b1bba386415e86ed1c4a187420b803104f221444149525089e053c563854705b60dbc71e46ed9bba036c71d861d082e00c413c8851105254940a28451044a08b422a844f0816547470e86ed1ac208040ec8af5029e0fb42998e150cf64fc417f46edaa3a387437683ed060a3852376c4170dda38f46ee80db1c7618740188279109e224c228844f082a077471b854b2a52254461e46ed8816105c0a286e12a3a0dea20bc0db1c76367420b83711c7a1cc46ee80db1c76187468482a304e6213c4828d9d082e0f7c1b88e3d28a20d8c70e836d1c4a114422a844f188e1bb437883ed082214cc70a8b0d0cf60c140b4847d05fe358471380b709a638ba684cd9d082e0dc471e945106c638741b68e251bba036c71d861d08a211542278d0929f209cc5b2884f07da241470a86f10cf60c1429982ff1ac24fc600a80b708fa4fc471754f981b638eca7c8ddcaa43213c48286ec9a130dc43988e3c882f036c71d8e210e72105c6ee80db1c7638841608451089e54845b244179a120dac70e8e211bba036c71d82c10c3a09cc1b98e25109621dc22783ed1c2a105c38286fb2a4254ac5be86510d12189430b552b8d62533aa90c0db05b5105e6ee80db1c763884160844f082d34266ee80db1c76388416087bd0f96113c71e874d0e66105e16d8b7e81b7105ca928ddd0062051406d86230c42389c71e8d092a42053c413884f29c254b4a988ddd044a08b4102836f2a563882a98c44f0a9e2c0aa96c225045a113ca948555160610f410055219a12377406d86211c7a188c71384170f7a113c0ea95212a4e38dca9485551ac21764060935313b5549e0ed81dd1ac20c1c71255219bba1884a938e3c9a13377406d86211c7a105c68495212a4f1e543cb8e3703ba3892a90c1d50a661ef411285b71c6e48542ec4d099bba036c3108e3d082e05143118e271a1210f4112822d2a2b0804a9482049a1337743118e27082e05141198225089e5454514849f0359037629c8e3681b7377420b803104f2214442788932a4238f4a9380db2a5a037420d843f1c49037629980dd1c4a07646b091cd12a314f471340dd8f3216dc71b40db905254946ee803104d23424228844508a61154227814d029e08fc06e8c7d187a2f7460d89510e0a06ec0b98c7b01b6524a06ec8291bba00c4a92814f029a08fc1348d0908a211142298455089e1c1c3848c9b12aa31246118be7292606ec0b980db9102087406e80db100d549e3bb95272a5b) (ReplayFast.packedGroup 6 0x1a3c3cb8def03ba54ac0a75523854638246cb8e331bf208941168455008a016468d950f00ea064c6f6836f1bde08146f281dd06622b7a5fccdf31b3a383c71280091c6637e4315845308aa2fe470887950e16184c30a829b0d1e0a8c358865297f33bac6cb8df31b3a383c71280091c6637e431585472a7237b49f08d1b009a12143988bf8a7eb114c22a829b2a46184c0c6952c97f318ac222845308aa113ca81864f18f630b45fc83270fca140406f93f49dd737cc6ce8e0f1c4a00247198df91dd63824a9d8ded2a6e3844399950305460b2ca778d1aaa7738cc9f084a69dd738947198df92a763bac708854108f222a448295391bda0d8c1b68de71bde1b2c3be86f2aa73114c22787332a0631ec74ac3ab185924067198df929de0a8c74a40099c6637e470788fd1202200445595351b2e54e47048eeb1c22150423c802f001213446ae84e51bfa54f633c92569dd738cc6fc84d109ba37f46ae86d3027219e4056803d0c2e007c0228eeaaa7738cc6fc845308aa000401780291aba346c02c82a11dd613446fe55399c1e240445595351b2e23f4a9c95371c2154e64008e331bf218ac238845308aa14ec4a084791a36000402c84870542157c30992d6aa6f114c22a83710f2a1c2c309829b054201641715535806611e42a385431c223824a99c6d32a4b1e543854e259c6637e4315847108a6115429995250546389468d805927c20a846f686112a6623f44808801115611e4000802f1aba3bac6fe84d11c1254d40198d96aa6b114c22a80590542184c228803902ba007c1af8de704de02ac6f08673108e1b2c2ac8e10aa6718aca8186530e661ac470895318e121a3aa96c45108a64be4a95c127025a0d7c6f355258a661834a918de7031a059c99a8d969c4b18ac026853308e225044528801090e229c43b88ad102e00a47129502aa47114c227893107d237b26cece331bf2383c22984550e4e548ca8293e107be346c14c829b0c1a00a4009801b0c26379c6ce85330e0e11e470888a90d9624143784d9d809a18aca928d9d1149549623889412a4a38441b895278a7a365aa92c5410a8e38246cb852f02de162c0fe8dfd09a63572a91c7bd0f960f843a955118a8e4cd2797c0351e5e09d2a87c04d00ed53e60188193057e5312a7bc0ff00e93b961828dc91aea134c77254518da604e42a9852ca7d314cc23c53e185a253ba968c27327be1942797c84b10ee540a78dd3b504e91836228845308aa0a6414d801b0c193c1605582fe9dd71844312925709ca1212757cd8104e53a5639c95029a7b360413c49299c66114c22a8299053653bc02280190c2234e469e84c509ca24a2746ce3308a61154312862b0542016469c4e87890e38962b880769b93114422a8dc38d0a02dc17f4d81a7be194a6bdc853101d1ea6009847c8c1b184c1af407381b635ec6e180730c1a1ea26a1c57919b9246e30c8e24919718749f0827690d72ac42cd8ab6901f009c13b47a99c66114c22a87a9259e12a23d4cd8108f60a8c7198eeb1a86013411b822508a61154254863b05a6048c70182a11d4e009c00c819900ee034c3aa816b109653846e4460d9af638cca77849f05a20a8c7758f1b1d4e380c31587390c3a1954302c90310a609ca039c0db1b86154403944738ae215e450241d7941225c42b78a1680e7036c6bd8dc3017608cc112845308aa113c03992cf093e199c6e48d4324ce06b4733819501fe258c4ae832f12dd01ce0398dc8817f1ef422987cb089e3a1a05ec6190e624b42039c0db0f9e1ef43e58455089e01cca77809705a202643628e671e363a9c3a981970e722a2c8e78aba80e71f2c06d82330f7a0894229844f035a01cc6a780bd032e34b474381971a5a38cc69c862b005602ec29982a31a36187413a884910a2212c400882910ee195439885711aa2121c2aa836f001a3cbc0a740bd817602f40ed85491a9102f66a78225046606b43de822d0f9615242a782031aa21d2c7574073844a08cc0d6802b01b614cc05f819500e60a8c239804d00ee203c409885d1002209c05e8605025604a40a880bb088a075c0ec80c10c1a246c3d489291c1d1ea62f180df0d362094421886b1102223c4658319071a4fa43d483f72565246e11b822508a6046c4af48258bc6037c10e460d846e089422a811b12b91816015814c817b00ac05e44739c6637e205ec12d00ee204c413814c80e738cc228845308aa0a6414d80450032006c308861305fe0d7c0ca802b0a6601cc77b8e451d0209b404f812d029a208c41487ff123618143068e190a9e3be2039c195005614cc2398e8d04de04b40a68823104a1ffc3aa80bd00e53a3674980bb0f7a089411685490a9e080c74688e71d2a076c757c731146d38f64af83af12c502fe719845308aa38f414d82a10546011405f8195005601dc3aa884b04ed02fe05f8ef69c7b08cc3de822508a61f2c2278e3d1dee06b405f82a3057e3ab4743c3e90e0e1d2a05fc04d08e600ac299951d0a9e02fc7494e3d8c2600ac29982c31c7a3a1c42882769d0f01340158e61902a39260ca80769c7b0b0c2288453032a38dc740835f024e543a71bc12d2a1d38963658e18817f09a409680bf04ee09d43108f2a817f212442887ff105202fc0a74dc39c66114c22a847d0026005c150861304661f2c2b2852c9b3b2004243855f0a59)))) (q (q (ReplayFast.packedGroup 6 0x214440a883d0e5a03d407f8d7103fa034a41ec6211a66009c13a884f1126214440a8e57003201140098ed3112a066403880f501a607540fd883d1d6522563108d33004e09d442888151cae01146b880ff0e5b06640384631813e02847218dc91d8d07fe370845308aa18ec150801b0032011400992cf05460b4c16a861f03fe18c429985411c12352473680352a3a09d4a638851031a20540b7807506ee03fc0fd8d868c63187c318802908f21cb445680f510a6225448082751253379407f8d5c9203034c0ea81fb04ea37bc6f28e09107b11643be841a8c63187c41e41ff8c3e114c22a863b0542006c00c804500264b3c15182d305aa07fc31881fd01a603d4396883d8c5e346a396c0290e5918c630f86311bca346c6ae802901fe1cb623c927500e918c630f862f806a3c6a0ffc6e10a6618bc0ff86308e530c24338c67b05fd18c6a8e83768c5f08cc11284e5836605ba243c45308aa18ec1508019008a004c96782a305a60b547198ded1d3a34b4311803504ea214440a8075090e03d4069845308aa4b3c16982d51a5a37b401a82a31c66188c13a8851102a22ac23c848709ca07f429a8ea889cb114c22a92cf05a60b546968ded006a188c31d82a1008a0a8c6d68e6110a209d2243cea31ca635b402694f6825f2054a87400980e6002407dc0fb0c3a186c6f940fb9db2188c707400980e6036c719800904d204bc76c8ef7006a121c9f08d4f009a19c413a884910a22054455807700ea11e473982471002217406d8e331dee4f846a7804d0752343c228844508a6113c07d80ff1b1a0c141838e4d1d82139439683df16ae2d940b9872889cb091c6878445065a116c4388f0b0cf2495c27284850906181c317863102ea0bac1f983f125211cb6687845108a6113c3968c1107da5474749472d88a2111422781730e5215dc623472987da0fc41c3869390fe20f2338cd4f057639ca243cead090e0a8c15f94ef1a9d121e75680351c663bdc22887bd0f96113c13a8851102a121c6a7804d00ee53e403a818d1baa1a4c3a6836b06e63a4c7608e7305c603fc22c8d8d16ca0c1433846939d5a114c22782e31261121e01a827510a222ac229845500b20a843099505090d19c61f68e4c890f11e4299853b0a6a3caca928f22825f036c03980090f7a1f2c09787270ce21d34382869312021a4c2298455006a09d4797884b10ee1ca403484870c4a0b8c14d47299c66114c22a8e8d1a72194402c86b105421b8e308868e8d270a8c16082c329de34b2338c0db00e654ea243c03504ea212c43b92c2825f036c039800904d2121c5fc8471006a24a413a884910a2212c4008125102a22ac43b8eeb128214cc2a385411c4235d496186530e521cb437188470d2604bc0268e86825f0ea406d8e33088a34347728dbd1c8a0d8c1b686711d023adc49d83ed11060d341a4812f071535d6719845308aa1894315829b054236f477883dd0026011400d8e5d02de01d407f81fd1ae938863708e3308a6115471086250c560a847518dbd1de2004c022801b298e54740c6837703fe05ba710c6e11c424b0a775c009006a24a413a884b10ee1b8422984551d1a3bac02c93e1054218443098e250ca61ac4a2dc43f0d1d3bae7198d390e623cba494c03508e209a4228845308aa0a8c1618299053653bc3068e8d0032184469482ff0d96349413c88491002211c339892897f301cc06d8bf904e6212c43b80db1c6601cc761862b10e538961be8e2506ed121e06d80730012121c2998eeb090300d42404eeb80e6036c76f870912022fe615182c329de34ca480c0db1c6601cc761862b04d2114c22a827310922144425885d1002205443b86550ca61ac43ee868f0c2219e433d82a11d8e390c022805910e21214699869909ce009c4808074890f036c039800917f218142434bf988a6115422782a305820b0c14d94ef0c1a34b46a886131a6634a41b883e90e1634540c68795025a35242a192f8890f036c03980091c66121c761862b0caa194c5fc8d33004e3baa5fcc0db00e64f845fc4eeb81b601cc004827310a2205442488010fba38cc761862b009a01d424285090d2e2404a2d81451dd5516e76f86b127ea1e5476987971d66089411684551b6e08140ee853915bd4fd63858ef98c2a1a3a775c0731dbe36dc1b88bf98e723a72243c0db00e60024719803504ea214442788ab112611e42438ef91dca39145fc8dbd06d60dcca9b8e811d6e3bc41f685b70b6a10625fcc5432a663bc2243c0db00e6002401a827510a222ac23c862b0ca614f406d807300123cbc315803504ea21444558479102a2124400848717f234549f087391b592fe65fc93e106e235425fcc6b108a611545fc805905421844347843f08a6115402c82a10c2638941bb95370a6a1ce47544e2588a2114c6cec13706bd2fe66a895371a9213441718928890f0134a87856b090d2406198945b10d224fa004cdf31c1e11c46ce8e2500122fe440088a52a6a365c7758e1106e254dc6f68e091202346c29a89409dd711c477594ef1a3614ec4a04eeb9c6637e415187312a052fe66f98d9d1c1e38940048e331bf218ac22a844f1dd6365c0199535115a20ac40b8bf91c12150c9fa82a30ca6548c70895391bda4f8468d8de5009a01d4a95c33906622f72a91c6b11c12365c228845308aa548c15086110c26) (q (ReplayFast.packedGroup 6 0x226220cc243280910563118035001209ac9da891e868b188c01a827884ff028c13f83451d650e1641288f8868b36cc01a86230e5a002413a82a51ca909fe051951d00120e146b88d691aae00d4311812d04f22124428884f1096214c0928829112621dc1ba837b04fe0d3430486c7068a1c9c3a38d8d05564b0a1a2d5250e16361c3bb81dd083109fe096827f0a7a053a13fc3ed1aca04b4238845308aa113c0ee8411081a361c3ca8c2317ce0d14004826b08a21154140827f108a1ffc336809d05fd0e16051951d070a36dc73e837506f610541f78e4307da395c096800908a21154152830d29c22d1442483df024a38ec38544159b6e00242288225045a11541f787951c863b4c10283ed03ba105456c4385806a188c13c885111560e142728da8870b00d431182791092049442e89270a7a25041f6838505d60ba43058aff801e0d321c2c3850011249e3118480870b0c346d2413188ca228449340a3aa3a37cc6ae8c170146379c68a8d9702620fbc6f041319bda0dc4708853b0d96187c01e8def0f8a11443de83ed1a52049c0988d390de624540928349070a07f40b5879d18a90e166f783ed1bda0dc468387c508a21ef411283850a9a38243ce85fb15fe16c462e43858012114422a844f17a230f40b78af7061a0c4c121818d07c20e1269cc451089e1df470481fd0a9a2bdc2098c3c9a530fb4365834d10ea049443089150de61df470492b31bba37f268acdef1bce05141bd8d1503aa00cc096853d029e208c413812511520fbc6f083ed069a180c23c4879869a21e44224d158a7a34521c2c00908a21114227838504fa087444f8d3907ba29cc6948a7a9a7311442278b6516de34a63f084649a2b37bc004845108aa0fbc6f083ed1bca0c345e88ad90a96077470440a3860e3572027c80b1062079a008c26b0146013c0084c179aba305c69485331bce00241c083a908a2114c2278def06ea0ddc09c86d30a5e34e468a8de09a7300f41d4800904f61f141168453089e37240558597003e37940fe82ad08b205bc5ab808305b134a669483732a4d34a629d8e109a2b37941f684591821305e6f380090702357468a86030c3e384460b8d291a9234e46cb4d49825a00cc0a6928f069534a61f78de100120e042288453089e0eec6948c10982f0fbc6f08c171a530fb41838dee982f11442298c170e0e304a68acde700120e046ae845108a6113c68a8d971a5206346a48c1b18260eec6168d4f06e61c146f7840f185d353e6f38009070200f41d48e1106ee1b2c37881fb122a05bc0928127069535266f38d151b2e00241c08d491a9e380a6a4cd491c0534a66cb80090702380c69c8d291a9f38441d487bd044a114c3e5854d1c1217ec3a787350bde30d26a4c55909ae3822694c3a90f7a114c3e58d291c221d3c39a8c2c9a531144229844f1a5134e62288453089e154c694cc1b14d6304c1b981611bde10345774d159a2a3572692c2830c120d2a68ac1450752344618383749a1f21541424d0d8a7a18ba684c017003a034a5fcc1952a0d25061f78da092530a9472b4901861a0cf241ed3b504ed204e1b282da8e5b214445584e58a7a11e220dce43082b0c3472b43ef88a2115433d8f0483ff1acc329402383fe00a40118d7083ff34cc0178d1083270cc419c8a5681b72044a70407388a21154394400981b6114c22a807300124b3c16a848703fe064c39683ef006a00a468d43ef88a6115431d82a10032004c96782d5082a3794708836b1bce0dcc6f7845907de106c07a80d303fa20f220dc45308aa4b3c16a863b0542004c1b98def1a36006402282a300ea204c449841b044a114c22a92cf05aa18ec150801b00260b4c11980cf107a1564272483d9c1213446fe87b38cf219c636986168837113c06981d503fa05ac20d8e090b6a276a1f7cde508b2346c683864908a208dc222822508a61154227811b125235744dc89a513920e0c333866907de136496c89e30fba1a643d944158c46114c22a863b0542011496782a305aa09d44288815082a254469344158c46114c22a92cf054609d4427889310a222ac40a845308aa18ec1508045259e0a8c3388077109e224c42888ab08a6115496782d305aa08cc1128d5106e606cc20a467188a6115496782d5031a06646a88373082b114c22a92cf05aa0dac694863b0542006c00c80131a621164698845108aa11e4299816f03aa10541f686711a491cb6243845308aa4b3c15182d51c663b0c6f98d33004e24041384193890e114c22a863b0542011496782a305aa1cb46f98d331b6e009c0c980770eab1d5442582708e5b114c22a92cf05aa18ec1508045054638cc3968623006a20f468a8dbd04ea24064288815112b0664a87483d806a188c13a88511052205429e8197029a04b4a8e80771a511cb62298455259e0b541518e331bf2346c6cb80290326543c40988270e5a14f40a6472d825a54746f341ff890e114c22a863b054200640228013259e0a8c16a8e3303fe1cb430f883d1bf2346c6cb80290326151ca87927508f120f641e8199032e345241ec61f006a09d442888ab102a01dc6848d148e5b37cc6998e571b6e1884013819304ea2144414881500e203d407f8d7101a607540a4812d2a3a39f20ffc48708a6115431d82a10032011400992cf05460b540ff8df31a66395c310802704ea) (ReplayFast.packedGroup 6 0x38460fe85d2907b18ac3168533107a361e6bc8e3e907b192429b853f1d6e3b946c64799806a20f2307c6490f323b746c6862d0c56183c39c85ff0c12368c7308d871c7e3a8c2998d7b806a4cda3ccc62d0c5617a42f385eb0f3204b493b8d239d0a4cac70f4799846a089c0a281af0c5618b430781970f9219243dd87530e72179455b85e9155a159c2f38ab10bfe18242f592f91d4638442cd8ed31d6e49bc3cc8d631c7e00aca8c8e18901f17a42f58d3b2656348a307c5e90bd63a949958e228007179c69080031e36373418286f31c7e18642f485eb101e4cac6fd8ee91d0a391c13484750d9619cc30788771cbe07fc777480f8de638fc4078d8d1c5a4a2c3098d90901f18642f485eb1af64cac02c8dfb1dd23a147238d3b04d211d436586730586203a6bdc6191bbe38c47168e1f1c2e09a423a805b0d9619cc78f8d23101f35ec42240039e3637346c68dbd0de618942ff862d0c563b7471f8d63000638b4945805b1e3e348c013880f10a222ac7308d8727d23a8a001c6f30bd217ac99583050c563a142f38d211da618243038e47014a0db475c83ed05de000c42e8849121d358e2f485eb1ac53c8e16892e29e3f0aac1618d229e370d8c6c64edd8bd217ac76e4f0f809653126e6cd8d1b47154c6c34d8d9b7a1bcc6ad8d9b1b4618746e68dbb006a3634456885311c6369a6c6c5e71a42371c23c84d10a6636346e94dcd8bce3484a948f0f1b99368e6ed8f1b0bce36f46ad8d211b8e11d43798d9b0c3a09a46cf8dcd1b46183c43b8da703ff187415e81fe9b47179c6de8d5b1a42371c33983051b453c6e2f485e70d9636ae93b8daa99ef166c67b4f0f9ba613346e34f0b8a9635e2754c04b239536f66b28dbd1dca3aa277bc02d11c53bc627384849dd718b402582b705093b962a68d869dbb18b431588919bbe4cac6fd47998bca179c2aa879911213aa66e384cf1b9936f66de8ea89b3f17a42f5862d0c56367c9958dc09b7b36f426a84db1e053b4e2f485eb0c5a18ac718932b1dd13a8e2f485eb0c5a18ac748ce2b26563b1271fc5e90bd638fc9958efc9b2317a42f38d909b7b36f437985e90bce3ca430c8ea30a663b4c7308ed724ee3a443658731266d3b4e0178e611dad3a8e7848ea31d83010423e4eb78bd217ac316862b1c7338e49958ef49b7b3aa48fc8dbd1d4613546decdbd1e113aa66e984d51b8d3a8e2698ed69b7b13747654d8f87da4aca6bac5e70bd649ba479c8f30bca17a4666856f19a923ce2f285e911c315e4a474891aa521794113822f0bce47e46ba47998f321742242c0530c661212379c6f31dba359478784cb1e3d1bce78f86f31b1e133c6de46f38bce17ac9378f0f099a3c94366c5492399161e2bc8cae88e314ac970801b0c264a2a008c6cb1056187c23888f3025a1bcc378823f037a1b341a6834b0b52161c208817311c2239443f88911082524c00893c29a8717942f485e70ae2350a749c05b25153a362a78d789d0f47e40d64d8d8bca179c6c64e8188fa005c2954e618aa2361a264c0b70d0a132271dc10109ce2592708c5e50bce38ec2578e109c7717942f58e3a8987179c2f584c31cbb005423e4e4d952a39162858a969c772a542b68a989c674ee43c04e218bd2179c93b4e11955e15b45584e0982d60812701c3a3074a37f61a98d158522185a559cd151bfa2abc2d98ab29bfb167c2d48ab8862b037c18a46bd8d7a17c26fcc57d1bcf23544534de18f9a1eec3624dd58bca17a42f58dd5140a13fc4f54dd58a1a17942f485eb0a0632aa6decd651e1d36ce3f18511252e1af647886bc9b5b0ce45bb4da9a7721e0a6d0d4c300f5365e2998d869b2304e42984d8d8f2a17426c3c5e90bce35b26bcc6d325c135d610085d29adb04e42954d6986fe0d2a6b1cd792656358a6b2c5e70bd6357633c84c09aaf1f643c44d518b76143c06082410fae104c19c93b72809353e3b981d1080d34e6209841114e534a69ed93ee8d9b1b343ae834c87cb09741f292529a4b10a496a4d15946252345194d078fe21d4a681c12d0d960534947834c985f087c9b94c1788e6075a609c6191c312f06029828495df1cc42bd494183b2487413c49298cf21312327c7310c9d224e134891e90eb1a142634863a7be09d2430c2c3101d216642789051c31215e1c7829e900f18ac32a4805892e016c25547ff805a009c79d472d85f20734200441b80620fb409682ef10c621744028849069a180c13c43ef850a0cfc437885885d70a9413a42838b164ba213fc03529450146051827f00a214cc493427f80a2028ca8e8d71060e39f40048db704fe04b40188eb3050609e4300860307de390c1f694e1069a09f443a886105d50a0e7598e7d1b6e04b4018853310a220a40a781dd1da6152c1bd427f801224a40968031088a3b7c13f8eb304e204b429988511052053c0ee854b1da509fe018812d0012106c141405184fe014420a44458c421b2c13a834b024a2122141c445109209d430185ff0696215c141444590aa0494692441b8602106a20ac3071ae1014613f80a3060e01446ab42e7803a0bfa028d51d1ad201441818d6480a304b46818623006a11c429e80511ada0dbc20a8d9080a300241358451088a114c22a844f07020a9c6098bc1183609d41fa830d06260b9c21e843f10a2201c5778c2f00a2090c9e884e59016))) (q (ReplayFast.packedGroup 6 0xf6495e531ba63617c2abcc28905b555de3ef8bb4aaeb15bc5d14d579232355aab9c05b09ed55c62bc8baeaadf0d3c1bd4c3787760eb461b556d8b9e1e72ab5c1830a5d55a61e482daaacf2ebc2bc8a4caacb0d3cab28d249f373e6c16482bd1eb9559611483a6aac705cc1c452458b2e072c2964f9ba17a0aec7cd48a38fce491445154c3a98601c2ab0c62b1195557e2b78ccaaabb04cc0c5555b8b6a1e22aacc0e7267136860138da0aaaf12243575555827e08eaaa9c1d1039214baaa8c02710c20134916554f83120e92aa6c03504e9343e6878848aa97165c4ef51f1a3e204325e0c63317815526110921490db21b44258274aa8f090c106c413125507ae0de944128b907a60f4820d03d555169959273063d550e67c8abb2a8315bc67543fb87f60de2a9fc095126154ee5be83af16bd54e616382ad20e954de4cd89912a6b14144cc552d971613fc5d75523877a2a22a8cca4d16fa0eb45af550f858a0ab47a85507949a2ed42b88ba0aa0729345cb8575175d53e628c801ea96f52dc55d8cd90aea33e2a7bcc9109fe31b2a7aca8b192615d463d54e980ca0a72a6dcf5105623d82a29c7e10492514aa62c9f109fe2852a5bd4b7156a15cc55054b78af215dc66954af92e615dc50054a58f721f1c3a9548f8e1e05cc948548d80b2015c1d351f7a3d2128a142d1f70509514ea4994e908c12496a298924a91708c408d548584c2494aa3bc7b90f8e1d2aa38c1c50809518e072831ea8a7243435a5447863a1abaa0bc0e5280b095409153ef84aa08029f5c0330a8e1b2c93853e9a57e536a0f0c5e103c14f6e1989286a73309349cc522b8e3648aa49fc24d127d1e6630d8798928300b44a0459d8b3a522a71bc0311c6d3cbe30d8f2ea7a70f2ca4253d18a1e518a973d4ef25cd4f3631a8ee89c8f4c3c7234111849e04426d1c59f1b454f1e0188274904b113441245a38b3e168a951c33925454f0e06f93eaa76f10ac9e353b3837e4eca9cfc24f273d251622689449da706147694d798a6635e23ffc0350ffd4ed620894b6a6e70964a3b536784864f4299bc259282d4b8612293cca5b3097c93048718fda17e2136c26d10e1228e3f388a2a587154ca7a529381ce4a0a45cc7ef11714a3e10f822b024143ae315862d21d549d628180d9049a24ac9b3810ca4d7527c15c82c71ec148e62c584c6a45747bc00f84910ac9476612a91d8a43b1c8ca29520d8c6a18dc3e851cb84ae52ba1c4c70f07113cee1798d4e9e5702ac05392069e4b17c4a2a84ec9e3709642fb4eef845208841014ee98cea185a76ec05f04753b4e14783a49d730b1416594a4927f0cb422e926b127d3ade1e683df05353abe31682849d5b002415582a71d593a9600482a9054a349a751c5eb01ce08ea748c243049a09244ac4e8584a2092455b4e5f8bba17846734e47a3c22adc8f0856b19cd38fe34280b70b8e131a71ac6a50c2d044619880d70a22044494b49438fce250a718c0d90a121a5c2764e2d8daa1c2a711c7e90e95385e2f3944687cb1fd41f24dfb84c604826efc7070ea1373634b8db29b7b0f840d74d798a7e14f46bc8ee29b2b356c29f8f0b1b29368e0de824503cd367e12193d29b230ebc1d68ab69b0f1b2c1a54bf99d1a2fe26bdcb910ada2e526b4c6d30a612fe6001847f0c92128248fc031243a09d245acca319a6141c4fe48a7825a1b2c906891a912309a448f929310e121ce17994b4907b14045c4480f916a2142001c003101d11c62f485e708e1203e2f485eb1121000e001880f004e1874915883d1c7e000c40782c30c3a183c425887710e520f63248dcd114e000c40782c3107a009c30e8bf890b317a42f58e90907b04b442c86df1079358e90d8e18914f14cc29f8d868007000c4538eee9a77187429e8798914f000c6fd80031cbe1acc307861d057a3aba42cc5e90bce049c29840038bd617a49958ddf0bd617a4995849b1c5619240018d8d0a7a186c0198479114e21dc71a860f03fe386a001c0030c9205146e640038bd217ac71f861910b2000c995849b1c561cc429d8d7b1bbd23ce2f285eb11e63354551809528e121662f485e70d9649dc41e40038006184c32488591b22363242ccdfb1c7e00c430c8e5f057a216413a40038006388441e40039d2638b402c87cd047208d43e4834300060e8c15092071a76051418183749a7719246de83051ac5000e7498dfb000600c43078eef1cbe348e30e82bd10c607fa001c6491b7a000c6b1483d8bd217ac691460f8c5618b441e8d3b1c7e183c7518d9f1db9183e6b4862b0c5a34ec71f87310f9219243dd874b107a183c6d18d8d1dba385c1ee8167034e2e64161880e9c2f2a8c2ab8e169b4735a4315862d1a7638fc39887c90c921eec3a5883d0c1e18940a28da31c2e15245514e178bce2ac42f28ab70b363ada6d1c235044e06b41ee83cb09364b8c7164d9f8e6217fc3048d7a9ad318ac3168d3b1c7e1cc441e85ff0c1217a42f3864924ee35a46c68edd1cc235ec7514d698c5618b469d8e3f0e6220f42ff86090de22454092860f0c4a06544078d9f1d46126c7168e851e4604b46b44d9f8e6217fc30492389a7720f4307862b0c5a17fc30486250bd2179c93b8da31af2153c3698d9f1d4614c40198127003611e497c928b114a06547168d3b1d0a049470b4e198062053270bcd691e45) (q (ReplayFast.packedGroup 6 0x5a4e3e087c7084a580e1a7960308095a3e1838675279a596c347568bab765a2cb3b968ead2332641988be6ad1f199c31a87c10f720c1c33a868f26c6358468493cd05421bfc16c837d0f3a00dc2e4816eaa935524ad7568d82e205ccad789c4acc306f40dd9660ad1756ec333968998a6064cb40c57917f9270e4dc96811385294e1968a529c7b5a2471e83bb076a26e2b44c9e512e20eb44e2568786622ef2b42c7d91e495a0e196824d2c12288c2098a66978f0cb45e35681865e2682b3fc7d5193126d64da832f143959de3339676acfb0c34448567b87520f2434689c5143e05cc209892b113e20e44128d9f037a59864ea9661142159de1eb96770c6a56ec3dc87c718a619d435792150bea088412f924d03261a3c2e4967b0ae22f7ab3dc5770ae227dab3bc3d70d8218d433a86af2b761f1c6298bfd0ada15e40c994372ce72f7c8e7d67b13552ff65fe967297bf2f7c198832d19052ff68e783392ced2f7e5ef833917f959ceb398a14acf727741978a06acf32a1c1968a60aceb301c1968c92ace32a2c1968a64a39f32441968c0498a759c46298c97065a302a629d1cf18a559c6b388a1a832759d40c98963065e2572b3bc33117c159d6544896f065a298ab39c9af065e2782b38d1cf13c959be28b8e34acdb15bc5ff55f58af257d260bc18d182d59ae2468066acd358cc6b0c0131ac1599e50b8a1f0b662612b2cc43d02b20802968c1172cb24e92875d0eb0c3a4b42b32c0df0631598e063950c944b28a41d78a24acc31094a09565f8faa3252addc0972b750fbe02983eeacbb10941a7872cacb71bfc1a98376acb31f3c3e6813b2aa9595e3f28460acab02ccb1a5631a86a226267bccf72c6158263f08460ab771ee4add93a7252956ee3e787c10f9a1f1cb049221023e022c06395bb2ca74c34b28c525245556ee16e86a12b75593e5848c4308223252b18cb3919f933de59c8cf6ac1319d4b0f86af27e6098caea96090f8e4934aa0562f8f821ee4b17879d0e121bfc294562f8f2a174c2a6837aa427039c33a921309ed58663e087b90b86585e384879ca427348425184a908fa1a3c2e1870924250e1e0b98386aa87550cb0b96191569588e2bc857119562cac674938f19b9585e2bc857119c95506b1195412c2e58bcb0cc56d15555506b1196192a8258c2b11d6232c2e58bc2b68a83065e2972b0bc5790ae2585ab11d6192c6215bcb11564d8c7a125ab25c0e709ed59263ef87e11921591e3118ea8ac8b2c0caad8b0eac87165c28e85d8ac83038c033563f804e48baa8dca6f075e2a2261bcc372a3548b6013922d04e158f6030960cac771f1c16c963700ca5832b1cc251048a092c51456379da65262b1ac67f05fd522e110948a830b038c0c28066ac6358c455d563385ba0b8c1e4960c988b32645858411188958c6545832f14c958be55a8a87065e2982b16ced3245158ae3ea84e4ac531c34272435b8c2e0d6c9d255d584425752b13ca87047e2c22b12cadb275a2c020abc1570359588e5ff832f1909585eb0b8bfaac430f74171560987ba5822b0fc6350c7e0b72a7bd4f70a161404635561d81be3c92b06c7cf0f821f343dc960cac3719f4262561999f2324c1978c06ac2f33941978c80ac2b1f8438784e4ac271f3c3e696118152029c11d560f8a1a13fc4c8560da5be0a82989d31318ed576e8f595db003d582eac28898ac134ce41189232ac0f15b454e541f843e507ab02c34f1a4a580e11483a2ac0300740b755ffab6e0deaafec70d0a2e2c12af8c5792be15436110950cabf7479ca7355f98a2e4c329f9c0e727e557de1eb84688dcb1b940dc55f58ae22feaaf9c50517b557c62bb8c76abdf1d743ad8c4328263222af6c057031557ae21a92a6abd31b4caf3c13906f551c6a408a8a884f109c1ab9470abcb15b45bb55e38af2258a402c805094157861a995d6abbf1ee43e38e1c9ecf3d9c15d9070abbb0264ae855db82aa06aa46fc3cb2b511d8630986150d5d1d6621992a689cb178c9d9876111bd0e260b981bb09c906e63878173089a1f5411f887b101623dca49838903721d62aecc3c92b5d55b6384956ca8270d5ca0955d787460e840c2829cabab08c4091550d84620482407c861101e5432ae9c21f08d9222e2dc888aaba30f74ade4925924a1ceaae7c7050e9d23ee1a7840491bf237c47d55cd8c6a19aaa2cd3b5082206eca2c4e358d5238d2ae5c6690e9557261ab8404ab8f1f3c3e6813302dd571604b925aab87071469255c1a8061182adfc03d02dd56f60b381b0ab774cac25455b983120e9cadbc6df0c2d56d611086beab670f5c21a8468ab630f2c9ce55af86a60e8aad6c5cd0f3956ae1f0874eab530d4c9ce55a78a42174aad2c47f1e49568e28b8616a4d749ac162949eab43097c2fe559f87ba567604c82e2ab3703cc11d5599a83a2ec2acbc095023d3db615282bb1ed955aeab58564ab2b2ecc2bc8bb8ab274ecc46493c291171e0c41dc83b03c920fe445883eab2313fc7924879857a0a947b547598eb20a0443c558fab1e42f415290f2ab1f0af41589070ab1b0b2415782bb20e9556e3ea86e72ab549d6060841324e9562e2bc89e4ab13171c9ba5587934e13fc4d755858e1e53aaac1c50317e55606286850317dd099613285fcaaff06241d3557d81820432abdc43327c9556604a9558a57b) (ReplayFast.packedGroup 6 0x4a6a5f5cbeb27af10fcace4f05abf64a6a5fbc5c90f392faeadd8beb254e064c6298f0527ae4a9c2bb959d2c2e2fda9ebd2a70aee54acb0b959c9e0b3c14add8beb254e064c62985772b3a585c4fe4f05ab762fac953819318a615dcace96172cd2276a5f5d5bb0f7259dcb444bc78dfe0dea4e1cbc71385013e02793d72b3d299e533832d15192b8e4b9895d12ca25ac4b085a52b25075e2e09374809f013c9eb80d10192075c1e4969a83af013c0eb80c901a22b8c1838087261a007c0ac835917871b4c1bd4bbf86b20dea4e0c9c713c227bc50c89c113a209242f1870f081e53ac44c960895c74f5c16e960d00ca12a24e3c7e12cbd210e06c80d717dd208660e832d17890786b3a8a16809f1ee4b3b804e837b16ec64a40838b3217d2027d5bb1a1235844e381d70d3a020c9eb9633006e013c0de83a9183e0c1cad241bd9ac258cc01b868d00d21a74b588f050d42342434f80bb037a210c183930d2b4a58342fe823d15c628a454688210b760782571c32d1446299c93a8a5890875ae454341bd9ac258cc01b80d30d1a01a434e96b10d42342434f87b9048e210c183930d2b4a06f441085f483c307845718503221e0c34878482181761a442cc96b50b7a145c24b84a108ee208456d8b0f2bfa2c1c57a8b01089a58aa410c1e101ae2b8c281882095c731c43ea88be9043043441084e2917f31c4a1e8c3a83c32f9c5e687d5287906f63dc85f50fc20cb422380bb0d221664b5a85bd0a2e06f45708ae315ba58a456c41bd8b320cb412385bd0e02145c24b84a108ee4cfc1bd8343117e140c0f081bd17d922fe2718571117e5abc5e141e1865a111c07e8503177e07845f548438176099cb0981712d7231ac5f08b091886178c06c844d0376210c40e850302195ae61968ae5181249d45f7404f83ae56ec6b093d72c6600dc34680692d6234244e386a10d3a02ec5ff944f2ce25a7c12085bb060e569460f83a92d722f946108c4718de11340b981bb0822178c02756b9865a49d45f949c7938e1a340eb56b38b7625eab3dc9df037a25ea4e3d6b303ae1a8434e93d7017656ec3e08d611a125ac4b198037060e4c34ad28c1f138e59eab5bc40f082625e24e3c6a11ac21a7c05d87b90bfa17d411e89c72d6b47342eb84a12c2b148424b49c78f7217d42cc86910b7a271c3ea961512b250f44b056158aee15c4b0a85d70a4227dab0ac5990d2216f44e387d50a2e273ca1e8980938f279c50989f513ae271c2239614acf726144b889f313ca26cc50f823f0b7659eab59c08327ae56ec4f08a1712da260c50c8e910776104cb04889f1072260c05d96b113a216ec6cf41d7810656ec3dc81d727524d545fe56ab8a0632ea0ebc7b92b76020c0eb96ab2b395ac66b087c12c6600dc06980ab015251bab57c87f2ac55aae3dc9677087e2ff40c996172d5615dcb56d52b17ef2fdc63c56ab887e585c3dc9677032615dcb5256178f821ee42e49616ab4b0f24ab482910c2e0d4cad256a9849208fc4bd4c0dad220cb46064bf7865a2fdab52d6a513b55a9e8c0873123055a964fe9669865e26a2acec6750d1d51be212840683af59dc62940838f7259dc9eb946f0a1a59a4ace808328de14340eb566987ba51bc04181d78d42075cb3480d1019215e42b6868d049e1a443e396a7065a035c5468a7f150616bcb5256a7849e1a443e38a6714b229742d780d92d4b525423f9684acd3075c2bc946f01064f5cadd824f0d421f7c05d8d612c6601a4b34881d11de1a34a4385f0acd3093c086857901b2035c52c546f81064f5cadd87c728de0c1c17182db183e026401b9669019258b498656698d3e1a742f682671a12034cb0983990c2e56961ba83770e0205baa37c3dd0106075cadd85790ada15cc4b495f912cd020e9eb96a52b4a59a406880c904a647aca37808302be06baa37c0d1019247ac3e787cd28dd59a6ad293d72b760264b3456a587ba56924dac9b513cd56963dc96772b4953e6a4a849129f15a6e3e39637183f0b8c16d80592c192f1e60f8339178d5696add81d72b0715e40c9546fad364b6c170801b23a1075e9eb959f03ad2ffe586832d15d1075eadd87b92cee075cb38897083af1ee4b3b81d72b76314c346969f0fb21a84a27824b0d221f1cac180d1019251bc2b78bff065a31bcad28c8497ff1f6434887c717e62ffcad2c5af2b4a5252b51c44d065a23dc610871119095a865f2840f17ad560e3dc96772b76314c346969f0fb21a84a27824b0bda4f5c05d8d61167258cc03491f128df51bc1969582a3e347c42f8569f981e0cb464d41d7ab761ee4b3b8c530d3e17b49eb87cf0f9a1f1c4d9969f05c60b6c01b8059054258dc06480a9014e099c11d818903ad5a7e3468a1f0d4227cc06f87b92cee27943f3844d04961a742f685dd01761f0434887c707520f244e281732d3e0344064843d098a51e42d785f12d0a23a447a847f118e202c45093c3036e1184508840f0b2e27542e28405292a4bb2b4fc9850d4227cc12585ed0f82599cb3d930cad3b47ac0d9569b8192057c96d568b89124872b43c1430a5d307eb438c1ea7af1ee49eb9677886257da9ebd6772d16026416c95bb0c6a1f1c9eb95a927994f5e150963d002600649eb80d2ad330d9c0d84e27884a389ab47c43d02c20df2b45d6770cce5a3cb45569786622b6ab4ad4012c11))))) (q (q (q (ReplayFast.packedGroup 6 0x25da086cfe301fe3e1207cc04f17d606f41c4821901f21b9408681b9084a206c3d34845aa92307a40dc425009e1f5411f881b107f0304a55481b8faa08fc2bb80c10b76140c61e900903d616f462047a797d61f5411f86a1018216ec45f41b9821a1a8434e83090d8226ec17f8015003a56940dc87110faa306461d875d10f60a062dd892d0f0906e64dd823f0d422f345ed8bbd050211240dd85e301b205cc41f410d88160c243608411047e1a8434f869d0d2226ec30b8bcd05fe30ec4a7894d0d8e035c00a8019003a178c06085032c6656947dd900b00d2304430e810d076a06e440d46e5847e0eec1968577082624ac44c889b123222243ea87b905021094372808329cd1b9634f869d0c2e2f4428b857117a50a06350830905ca26ec94d8711179d03e634f869d0f721f1c37286170502102c2128c4911ee03e41d483b52a9226ba07cc6a118e2178c34f869d0c2e03e40a38c7d0a2e15c464342818d3e1a7430b86c717ce25544a986a118e20a8c18486c1101226ecb1a80c10a06005400c801d20163eec80095a50c3a09cc25889af2c1a214c42282811f891b9611f86a10d3e1a743e3844707760cb45fa86170bc603643729609113e1e9c2128bd90376087447bc17102e657644d747a78d422fd4388c0c10a063fc2372c40b081a26ec5ec4219871208fc0de8beb0d421a7c34e804f2b761a443e389ab0faa26fc10c89a513b2113406f85e30c2e1b9421289c903761d74a4789b9079223da372c6a10f820c24172880913762724b2a954a843356ec5f58389135626fc0de869f0d3a013c3dc87c70e22178c10c84250c2e1b941e495488dcb08fc1dd892b113215dc3ea95bb0d221b944a387a7136d251e11f83bb125622642bb887b0ae2273428b89ce8dcb1f544d1958513410866add804f17d60e244d589bf0e22178c11f83bb1256226c48c889911121f5434f869d0d220c2436082e52536271410c82ff128e25244d18015003a16ec30b95a50f121b1c37289b6938b2fac0de89bb8d3e1a743e087b90c2e0d5c202821f24291c4611f83bb1256226c48c889911121f5435089a70e2210944e5887b276a26ec1a183c9244a15c44f549bf8faa08fc350869f0d3a1f04348840b2bf6104cb2f89a513b226e430b844d01be178ca09967b13be1d6ca4749ab97d60e2434f869d2b76185c2b894af0a2e282a47bd5af02e2062410e89dd0e1a23e23d3d4eb137a1c3428b89be8433178c3ea823f0d22086406f89a513460eec2bb892b261a1d744d4889911ee1c3428b89aa882f1a84358869106121b048cd8ff1214e202430e82691dee4644424884d08ea21bc19f83410962037c1dd892b113e233498684ed0d8e105a388c6a10f820c24172930d253616ec4e5945d282627b21c4c1bd07120ea45f587b90f8e4c34aa486c1183d0e265f595bb0d4220844e2850308e62fac350944f2b7620842f1823f009e28445718425261a1c441c487a10f4e1f6c5f28c47184206ec0b9821d1102223ca95838a8e230f240608fe2871308fc3488389089a0cb46238c2103761d740b9821d01f223e40a3871118f6145c6424389847e2f945eb8bc9088e0e242304ae381823fc2508c6a10f82102c20984110612311c404930d0182504c80084af19192716add8beb0d4220842f18473047e1f1c4f289b30fb6104c06f89c5075238f4b4989d503761d74a1a892d0b76539a4e2d5bb17d61a8441089b301be11cc4f284130fb6111c2f1823f08c2227c986823f0f821f1cb30821d02e65a341e489c490631ac434883090d820b948cd90a7063209ec875482193e62fcc1968c6e88e75a7c50f41bd8f7259dc23993cf2cf211cc9e78bcb17d61a844218a11138e2b8c34887c7048e2f146218b0918d6112420881bb0eba178ca478821079250d441881bd29bd2f161238843088e0eec1968ae517aa2fbc20981bb0eba178c495889f113208740b98bc5079250d29e7cbeb142211cc57186a10fbe58e4b188a672cd20cb453f8a2914e6141c9e756699446295452c85b32742141c2f856318af22842571c6a10d3e1a743e084252cbe1b0460f83a915c6271c41086170e1e504c1ab8405036e59e45e5844b0f821a4412381732c622f846448c6b2bde177c1c25631865a5ae45728c0101fe104caf1c5bb03d52f2e64a832d18112b8e21287df2c7214342bc94870be223a447a88c711425a0c53f8a570c2e4f0ca098a84935f308c1968bca88e728445f586a12b761a443e3847315c627844b689af1432260c4e889ef1d220eecb5b89c103761d742f180df12560f24b184ae388e628445f586a12b7615e44b2856d0ae625a44b384ff0a2a2b8a239ca1117d61a8434f869d2b761f0421295e312da4c342bb89fb0a2e11caaf1d5e30af225644b98965290e104c30b84ff2332504c2ea565f87925a4a508cbeb2b7607845088bff2d3e597cb34850d25c159a6b34832d27422f5ab34d3a1188d597eadd81e117fe5a7c2d9869f0d3a013c3e084250a1a185c06094130baa4022508d5bb03c258e45f586a10d3e1a743e0898513ca287cb338413142227543ae947926f5284621294790c2e1674a098a10ac5705ac104536f8b724dbab14c5bb107206ec20894dea5231c3494855fd8ae259caaa5d29b111224b4a7385990b52552aafdd6b712f610444e4487b90f62224a49952b861a) (q (ReplayFast.packedGroup 6 0x573a571c0330a8e49c2536c6df2d0d106e052841a92ef25dc5364ae1a8aa533256fc1e528024da2512d3131925253e512894e94df53d44e2d5f1138929b6b1c9626944b0eec5124a59875e0eec537481b9b22206c1dd8a6c9397272c52c809724912b5e3f2846494cf32042b88a8694bf238454f49c5938a2a1a52cc9cb0d560334063830528c60a2c43d4a558fca1aea529c4410f821ee4ab649cb8d1a272a478c8f10d71288e09b816e939719d421f808b012e575408f961f018e1abc07389cb144658ec9094a2385a62846b35887a939719d404b961f0d5e58cc24684a8938b15cc54049c1847e501a35bc7e50d6d26fe666856f154526ee31688ca93731f9435b935726d126de470930f135f581c54f49ab8792380a4d2c3c90312553cad78d149343268426b84cd230d26868c984cb231525e63e787cd274a0464968813306f525deb1c8249048628ca4b5c96b081e104c57c496b98ba103459d495f85e60714215840692bb16940dc49558eba06ec41d4953887e0bcc1ab9314907720ec3c2494f95e60eb451b494d8492090c51b4949a76632324a3c6ab0dfe3ba247bc0e5012e501245fc09705b121ee21f801f1dd21bfc1ac95e6908b22f44754831a5c248c494d48258a2a1752410c1c928dd206e6c88c348c67072cb2143ef8c660fba3d3d4011b3d1b96372840f08262bf2372cb41081a318a239caa3075a30b20dece2706f9013e02781bd04be53521c4c51b0bb106f61c486c103790fd626991788713013c1c487c707a256a49e6959e871356ec3dc804f27522ff41fa8388882f18f4aab43f5ab761ee402793a918a61f1c1ee809905b258340328416871356ec3dc804f27522ff4add87b9009e4ea462986750f8e0fd431a83890d5d105e2b693c117bd0fd61ee8c1e871315b4a1b91ce863357ec4f34219845208c405c91ea83c31f3c3e6867f05fe5954057823a837f303419c969082e314341278170837b567c02740f98ada59ca027c7b901f24ddc02741b98fb6103c9d9937129cd013e3dc80f923962fac350869f0d3a1a340dc804f14ce59c41c487d5037a295c5438617049e14342d785f111d2231c9e18a850a3614848f08a80837b1ee48e5838901b259c43ea8691065a093453095810c2e16bc2f888e9118e13ac2578a5f0a3614848f08a5a809f06e45f5868d0f7203e48e586a10d3e1a74add82470432013c0f088431796185c3dc91cb18d6178c4e387c1087a57bc2138c43037a0f241a986d306ed06f65f0844d0d223074a4781bf1912146caf8404f8af22fac35080f9087a013c18482e503721ee48e586c10a1a177410c82470d1a1a7c34e95bb0f821a442398821289e06f430b87d90b5e109c2f88c4711d21d7493488c706324f0c13d8c8d2ad21484b5142198372091c5f5868d0f7203e48e586a10d3e1a7402795bb0f820cb4ac0821903c22f2c4e383bb0c2e10f4213830917aa202420791911fe2582426a889b05032464a73421983722fac350832d2b02091c34687b901f2472c34f869d2b761f042bc81bd88e6185c2d7842717ae5a84a4d41b997d61a343dc80f923961a8434f869d2b7606e44b9896312da25744b889650b5e1f5412884ff0c2e17c447488c7278625ac28d852123c2259a0dcc7b901f2472cadd81b92b1627820dccbeb0d1a1ee407c91cb0d42013cadd87c10d2210f41848809037251e41dd857914324c3421389d11382103c1e49165099e3f720dcc04f01f209245f5868d2b760a8c0dc8579087a092435087c1143227bc9868417081e109c4e841b9887a1ee48e586a10d3e1a743e0869103c211cc41089b30c2e1f6406f85af084e5a142f889d508fe23a42079269106103e607c868d17d505c606085b124c903e60b880f9037a2fac35087b90f8e59dc53396710712178c06c86e5048206e410c8d390eba06ec1fa83c9286a0a021faca670eba1b943ea869107e91b96514832d14450fd614094eb0e1e294c534428194ce1f54140438994b20cb453f421994e60cb452a41718f7259dc07c95bb12e225cc5f586a112ca25744ac81bd12c63a442dd8171037225820b8c4130bc61f5434887c70376539c49b892d1272209444494eb114205c49da870f08c20d0c4af83a9074506e621289ba81f31ee4b3b80f9037a2fac34f869d009e1ee43e381b917fe1b0410c861707120ea442243898d422c0428185e315b6035c226869f0d3a185c58787d5048e1a443e38389084a0c0c57a875d0dca0f241a995af220a48948ad8171160a0fd494846e5961e1d7420586a11602178c56d844d0d3e1a7430b87d50d222bb4387948f29d606fc4968b070a3659121c4c6a11602178c56d844d161e1f54360869d0f821a4418489bb101258d4b2a8af5002a00743ae95a515da1c3ca4788f9037e233458396250b2e11fc2de847d0941086636082470d421a441dd832d0fc22bac56e930d0bc6086420584252c122b6444c889b29d62464386955b15c2145c56f42198d422b742f18aeb0fc21a743488309137658d456c8015003a103cad296092c162b5a0dcd5bb009e2fac0de80f90d421a7c34e869112f65aa44c2898712fa0eec3ed86170bc61b040dc840b084a58244bc8899113653ac48c870d2ab6260428b897e83731a844be85e3130e25ec3ed869d0d220c244dd89792bf658d4b048015003a2264ad294eb0e1e) (ReplayFast.packedGroup 6 0x44ea5c8112ab770ce456b55b38fee1b12ad7c65f24b925163818e2290d319343ee80d7249e21a44a255a98dee388a03dc54f08f901e638b8564800301ec0008078ab4f03946fd55a58fe617d2acfd589169e266c1968b7cab1b455429a91409ed75ab4b524af995f23dac16082b520d1054634b8150ab1719043e85589ab120ce41978988ab132d1c198898eab0b007c9948059064955d65bf899d06722ed286fc2a50572437a6b4cd690ab955b60188275243605222a0c541227a45542a3903a95f3449c57c9080aac7088c11580cf27de59640b494bca7231ed43df874a8eab2fe4379466584be117e3f9921482a31f949c8845e829719943f886c480e303fc3aa8070800b0544002814a9b9f184433b92890cd509a613482a90096373c138555f8a8614044c894d517191af635e87e50672267c4c695fb29cd1af65c0954916ca16263eb94e689d71f8c12286bc842712bc34b87d70b4a1d6c35a8911112e23342c4821309d52b065608ad1065e2b1aaabc2c705624362aa7d549158b103c562503583b6077c81a5497816e370ca4b801eaa972c0461d841118e155265638b8108222d9259fc40f167d25ae4b5964e99f70c749b84bdf8fc61f6464c4b37865657ca2d4ccf119f616a459b4bd397be2f4aa96c547124d4f465a8832f16fd4d5e19893d0a2cb0be49ab467f8cfe459260cc1fd1831271e3ef89c6848f091cb54552b8fba5922a7ac7ef2b6553a638e95aea9b70ed4ab154138ee6504a2fcc25f0bf14eb634d93aca9ab1fcc9a948df8e3a237a213c76d084d50263b39588a50f1c8caa750d38c8a53a2341c2250d053e1e28792869ed7434c153908e95f30aac864487b8c7a185a0c2c1850d1a272c43d8af92b9a02347b5870908fa12847b586ff28113dae3dc93530f8210fc3ce887b06fa4cfc34689cb030a2be4ae68675012a3dac250863d1f0e3ba420b965b12625504a47d1292102448429d8926a2af137426b8fe2937f1cd439c915690f71a3443d49af937e3352470c8e1135d515626b84cd2271307e60f853b0a7a40f29a7d58f269d513e4a992bea86b068411d487ba8fe21ea68acbb1173e15c45254a538a0a32942bc8a8e90f70614529849d0c6a50d443d87950cea3e1c3574979a116249c89d487bac96039c3ca843f030a0234040897910f602dc1844a53a86a1ee49a98185012a0ea44e587c7160a0fa45298d150d5a5a2caa04d158f8e2c143ca87b926a6061404a86751a2a4874aa08f8781ca1aac21f8185011a02044bc887b17a30bd41844a538f8e2c140c2808d0f724d4c04a8675289e294c2508a5f8a9211f2529c6a90b321224aa18e471f0e142c5e88a5314bd2f4621f8bd12c323ba41a9962ea89f1f1c58285990f724d4c0c280951a2a4874aa18f870a02142c6558a95288f15c465e4bd1887e19d45e84d158c7a02043dc93530d5e4e1468a5435887e061404687b913961f043ce86ff0e121c1423e95cd0942502631e8ee8980b301466953cfa5d24f0e2e3951ea23b454c8aa911d114e40ea9d4c0392b8d4dc602c8c8ca003134480053698b4e16c46684fb99f76132c7dc5357839a51ba87bd1c921860aac87b5313948215d45ba483da62644d22a2c4db09ba44ea2a1d52d0a1620f22a0c543207a150481b45438a8a150c8a0534fa116453c15590cea627420c15590ca97e30c9c5f852eb87722ada5adc3af16b54b4e131927ca5a318fc14d5291a5ea28da932c40d14f143ce8798ad6980b301455092498ace2aaa602c5752abd2f7e5ef8327066a30127c3c6911f0e294c4bb8a55247a299e5338c92a47b1f8c9a786ba97ff2c5c2068c4a90f321e45ff5231958e16dc5ba4b5596aa10345614bd397a62dea909ca4d14820cbc51d4b5f96ae2d0c1978b5ea3ef47dc527856d148d47de2bc957494ab295456b51e1869e4c528e7c16d0085464e5ed8b7ca2cb18fca23515b86ca0dc495a8d24a1e74d5c35b50eb94aa4da27c3ca6f1c8e250c52f4a55a6ae29520c2c185023d3dae130843525a521e6ac6887929b53d8e85c826d20f93d8630f90c49ea315bc6564e27857648b20c2c68d0309284615f8f62830b272c0c287052b9a0334384847d0955061606380cd0f7219d41828e2728c6061447386af01ce57545084a2386fa288c1bb41858f821ee421f879d018e0334a3f89cb2b9a12ac99f837d06f606141f4825b270d06161a983511dd24e9431e81849c4f1f043dc843f0f3a1b343dc89cb0f8e389c3a783cd23ed389e4e595cd0955380e1be838f06f5345635692bf2c9a145cad34c639a2a318c7b08f51056a3d5a631cc6305820a9c7b54c6398c63e1a68acd1505960acc15f90749b23006c14f4d159a2a41ac15b90a09a2b0b0c15490de991b18fc14e4c6385563d9262ec035188318b461ac2ab119500a60149270985b48f431086232281307e8a0853f206d306601e8c118a9a547a5ffcc111efa2ffc7aa4c1198224bac8344c1185860aa48694c0d9efa0b047aa4bff85860aac7b14bef86e206b25f5c32b14ad2f7e648832b17c12f6e5b6840d15a12f4e5d7832f16992f463ca8bd102de57fa5e8c79502722f3e0a1837a9797132c8444bc996f62b3c2068b6a978b0fa41b0957e977b1a94925964a95fb2bf4a044b058e0a388a57ecafd056e0b0c8384afda17a0aa48794a5f94be335257cc7b90f8e))) (q (ReplayFast.packedGroup 6 0x1a8c41b883317da207444d832d021606642324419890609f42948cd10912178c2ef841919721a0e3f695f08833178c241827d0a52334424485df28f62c549408c69082621c413189ed0446145c2b082150f4a143c06085bb196a10643fb930d065a1a0c9a58bec90e3178c24485df28f62c549408c690f5a08442fb85fd10e2166465a8cb91aa2104c9de89ed065e0cd45f695c5170d334694085e30bbe3344a3d8cf10bee17f422f921510e215243db87b90942128c2b2866b0462025c27d8c69162a27b465a8d51197133c6a3d92810bc6177c10a82110442088c131825f0aca01e43db87c70bea57c427d8599197231a465b8a93162a27b420983bb2d2a537a668c5e30bbe3344110822304be159403c87c709f6327c65b85771525334622f92150f6e1ee43f685652bb212da294c61319a248543db8cf10a52123cab54cf199a217f430888710d1d33462f185df0bc2088411192ff195230ce24586a909f512de2f185df096e327a33ec53b1db509f62ee85df0bc632cc2f08cdd1bce09f4668966f09ea362427d427d8bba177c2f18cb31bce51b460085e119ba487461984830a663664678850f141a592c07384fb0f8e19f45de8565098e522cb1e8015012e11f45d3827d0a7638a26cccde70bc6177c2ee8cb30d424a0c27a8d89816235f633c84c69aef17842ee8ce50bc21774b25850f140935ce27a84f70f8250c268ec5dd0bc62c5c2998a951a3a051c7648db9099e05bc01e8d7291b3178c2f088d89ad73b2426b8f069abf132c2668ed49aa73c342658eda9a9727dc2878cca896f178c2ef84b69a3b135c26c84cb0a8e3c1c6be8c191b89344e3b5876f0c2d2bbe2878ce491b7039c27d48d9993a32bc3738cb091ab282c3738a08816b02d426348d3802a5802401c6370e36185a25bccb70dce32e2240c03f015a034a06ec4830c32120425b80dd08fa473476080210076357c6ac8d1305861cc429f8195100601dc006950881bb1524241853311b6126c46c803b0e622bbc46988d51002245c06e85511aee36fc48d8e8302861b7c68e89dd0a2a34842668ee69a3b38d427a84fb015a345e077801e91b7120c2998aef11a6200406e88d5122e1cc4324855111b636246ac8d77123635ac26686df1afa19e430b848f0916277246dc03f0952236c28e851b0a2a27742468e352d22007a4eec5e30bc2177465795a51955236e2f185df1a42379c2fa87b90fe6598465b44b7890212dc241803b08fa126c29984db0a92236677980dd11b22bba25bc4811c2a120424184db096e14cc4ee8aef11b6214c2a488611c1527762a48d4a896f120425b84db0176120c23e89dd1aa6040468b8d1d15de224c42988da9aa717842ee8d530912332496989f69aa7178c2ee8ca113d253543988ca493bb133c00a88d702022774494853f1b89277646b88b1017617842ee848913ba281493f927d1552095459581471b32022c1618b9e93bb177c2f092d32502277450185e10b8216fc4c08a0b0f5a085410887a50bc21b9c5048665082625a441dc1471075235e29f8d16916314fc6e8457b8cf2185a25bc6490951120625b848309b2135c2bd86190996235c29d8ddd0902382a2bdc4cb11ae362430c86490b1614ec2bd88b1006615346ac48d78c32235c6ff467391aa245a25bc4830c3237d472c86b31aa502962f185df014a19cc25b4de78bc6177c2f085dd19ba12246594dd9803605ba577c5e10bba2bba6c9c5c11e35354e15e8273109621dc398865891af00d42bdc5e10bba14ec39884791bce15ea468c05b094122c62f185df0bc2327ca058cc6850715341414591806e492c27880ad0b2208ec08c80d28afb02b400f45138156007a241c4832cf63b82241d6871bb2144c24196831b25120e24f8d530bc617842ee803f08fa126429981951df615f402688d31002120a289c8b11aa63cb4b438dd90bc2177473b96831b2600fc23e85330a923c9c0ca84cd0afa3c4446b86791a42495c05688d10a3a14542895683899e136c7888f271cbb19e42a48e5d247122c6796803b08fa126c77d80dd0a9222c479388d109b613346c98f11015a19e469092570a3a145473b85138bc617842ee851301ea034c78d968319c9236646c88b2ad23029c056920281bb178c2f080dc9cef1acc73b568d8272007ab45c7f70be95a1eb3d8e151dc15a0ea06801eacf7136426b84cb1b263c9c6ee8f10acf31fbc23456758b1e14bc295871b27810bae31182eaa45f009c06980f5245d4e7e2d98413273d59c63f185f091470944451566b88a61c643e856698d12185a43ac0b710e95986a6885f6acbf097c2fb51d3a3a60a82b2ac71f0ac9593e28c9328a87f06ec94d943f29bd53fe31094feac9303b414f5631901258c426256458b76169459456438db61b5c3e8563b8e361b6c3e8563392522024b18c0e9240d21b6436833cac5f18ec14f55a78da21b3c3e8483580d201bc0ab8aa88f4305640b4932888bb33a42078c56862f037c18b438ba6c20c14ad341e582e6079441a8833105a21fc44d819b08c2117415787a10715589e38a87130c2d58963458616ac3f19a41ef82e2a5bb1fd41ed92dcac0f1a5c28486ba8227093408955f38e464f0486983cb250d0f561ea9380abe317242fa55ef8e2e1d2aaf3c489249a576611884faab8f198c68354b98c920ea4944869121e5) (q (ReplayFast.packedGroup 6 0x32c433e84f911631ea456f476583ca042c2f185e10eca32742de85f50bee1fdc1318cad0a1e27aa3b2c1e502161d942de86830bea51143fb95168ecb042c0f286d70bc21d943fb87ed1996143c4fb8835aa2e13e23b2c5e1250231cc10a82110f4a17d49a99377242a16642df89f7163a097c66780c1153a104c1dd95c08daf1c9c0f2810b090617843dc85f526a616fc2de88d90d42352c33ec7270dce23542878cec83cb042c06e84830bc217743b28aef106a19f456f88b10912122c68981e524061a8467286d719ce1b9c67481850a1e347236bc4890f721f1c56f920b0e9e17842ee86a119ca2fec3348b9f06561f3c2ed821107b652e464041e591ae1d9407585e10bba22c4244848d0272007c27985db046e20d429992d72c861b5c0a2810b0916344c2418aef15be08ac2cb859925da482c06e867d042a08440b4816316562aa469a8e5f0cd24a243fa8b9f2bae0ddc64083b71862102c0f24d358aee20d246bc10b0eca039c68e88351162120c06e8aef0cfa127446b8107183d22c63b2848302162bbc41a8adf09ea13dc3e386a1046249346bb483595de1d9408585db0bc2177441a84a31162332428e851b1c6a13d427d84bb0b2a162c11182372846157241acaef0eca042c06e85e10bba1224246848b1992344c28d8e350c2e12e4905920317f608ac111823101ce03ac2cb8d1d0b8617146748b2b26ae354c672849d0cce2e7c41a8d3f099634d2577c765021617842ee8aef1ae612242468cc90a3a146c23d801f1c6a12ec07592029ae717842ee88b11992147428d847b0a9238d46b984fb0976345a577c48302161d943d480dd1ab2366424c84f52c9613dc3e38d1d046249343b286a10bc217745774d998a7e375a6acc5331d8134762f085dd140a1224458c52110e11ea6299847d008214dc2c588b08ecb178c2ee810b0bc232ac3b285151942120c29f85370f523b0445847a98bc617742f08cab02161d943d48515239a4cfc6ac84cf1b891ea62f185dd0bc232ac08587a9170f145465041cb8396007a3d4c765170e178c2ee85e11956042c24187a9095212442478ca88f531d9429985e30bba1784655810b090633443d48ca899a317842ee85e319564c7c32f8cdf152932a629185210b16185c25f801f008214dc45847658bba178c085848319a232843b28adf8a7614dc2c58ed48ecb178c2ee848302162e1c25584a30bc232ac6688ca10ac22b7c3b28cbf0dce32f4331866919762e2464f8a9519520f6c6358335183d32a62f185dd0e9e1fd463583b70a763a7a64fc3e103611d962418adf0bc617740858b870956128c31c85e11956334465085371162148430b85610ac6148c2ed8ca9035a089412d876495bf178c2ee8b87094612ac31c85e11956042c29086170ac2158c291848319a2344c06e8d1d002a073c2cb8adf197e4f3c6cc8c7f07ba327a63fc5e30bb617740d99233044a1d964f7876518fd36663f495aa95bf16640a285e30bba32842f08cab042a08443738cbd0cc619a465d8b891b3205841f08b172466498c4f78c6b066e104c56f4d998f62178c10885dd152a05bc96e8c6b076e362619a90f29a3b178c2ee8b8709461784655810b0a46120c2488cd11942007c0b181691a3933c65c48669197933462ee85e3184b178428a8caa970f178c2ee85e11956042c28a848301ba042c61285e30bba328433e849d0bc217742f18cab0216148c6508483184a12845c3808d011e00e44f785371162162c6548cbf0dce32f43318c7f8a1e32ea5c3c4830216178c2ee8ca1184a12845c385e11956148463f822902fe47bc54a8cd10b2e12fc30b865f19bf15dc65e4b878bc617743b38d13197e197c5c34cd18bc217742f18cab194231fc8f7817f030e08c411484830216309425085210a46162c6548cbf0dce32f432f86690c2e026c66880c50cf602e2668c5e30bba328468e84829953042c24185c71a3931fe241810b184a12842f085dd0bc632ac291856500f24bfc3db87bf100632f43738cbf18fe162c2e38d1d0132327e346866a98ff178c2ee810b0906309465e86e7197e178465585210a461e7422086790d0e19ac04c8d1c984b178c2ee85e1195600ec5f6c51508f92e1e3738cbc90e338d427a84fb097208c441bd6550c2d10662f085df19c6086c3fb8cdf250231fc2878a0328f6098cb2284190bed14a69dd8460896f537c13ed40108c1042e2ef85e104fa042c25b8ce30d064d8c3f68cc70a562ca49a99355002e007409c8a03154e034c0a380c11ab112de13e92810bc2177c0858c7f01ba120c3d8821104361fcc3fb8ce119be1b9c663947b1652104c25b85990bee26e41318339140512de2f0810b0bbe120c13e821b0fe633843738cc70fee337c9408c7f083217dc1318a03067239ba20cc5e10bbe51ec59484130fee337c2f18ca90f5a08442f9850f14064ef419a93f31739086e94085e10bbe31fc3d687a50bea4d4c9bb859914062ca4209938d042a537a085c27d0a524a0424185e30bbe08541088cd1091215846348419193e042c25b8cb908be1fcc33294bf0e9609642fa8a93075219a458a8599028e2e1c1e6841303ca3092085c5df0bc6120c13e852919a2122420c8c9f250231a42b085db042a084410d87a526c61fb492e8b150bea4d4c90a859913da089412f87d11526143c0608cb5280e) (ReplayFast.packedGroup 6 0x20ee21e82048f5f1a8411187a9891613ea3b2cd130c2e12e42cb44b781ba117404981310bba17842ef8cdd096e1c6c2dd8ebe8e370da41b9836f0bc21774664870719ce10c464085bb1ba23aac7058e8f07760ee4a708031025a4aba22ec093026217742f08cc90bbe337406e85c30b8a33a4595845d096f102c20984111902315c0e88773080a0d94234445d81ba04c404985dd0bc233242ef8cdd0b86171422e8701165633a42aa85990dc21eb410a82110f4a1e0c49b883929be079c50284d9099e4a4c9238ec90c7215ea22ec1310bc217740498cc90bbe33742e18ce50a1e281407395170dad04c62fa813108ba16f4341841888bb04c404985e108ba332c287935313ed117606e86a10bc2024c09885df198e17d42df85db08ba13e4ad3445d8d421c2c2fe866304461d942c64131a42a088411187a28127024c098845d096e177c2f08577242a17d412f85bf154d13e61129214896f037429980930e4e54ba22ec0930e4e14cc06e952f0262037425b87950bbe17742f08cdd0ece14cc2ed845d097213e459585b71d7e177c2ee85e119ba1d9c299945125da16546e88405028e315c554840d1172320227cc767038e1b4ca2886171c6a081411182252b1613ea25bc79701b911763699244843707443b984048127086c2f081310bba117459584b71552397c06e870507c233a42dc809309f2104c640825d08d513e6098821b1cbe17742f084b71552117459580dd0e0a33a42dc80930a66176475f40938bc2177406e870519d21b843d6821504221e9420583690f064c9c49b8939186220e445081e7012610c46404093817608443d285e10bba4d9c2308105075628145cf80e70125117610d85dd0262178425b8aa91cbe037438286fb02c24b7471a8c8108ba10f412985df0bba178466e81c7040a08046da95290a7a3ad225bc1310436397c06e85e10bba13e459585df19ba1b843d685db042a08443d287050df64b746748e351902117425b923b18ae1c6c4968939111222841fb892b06860ea41db83ad173e30c4b3583a10522344a38dc5b50f0512de38c8c31075a16d46d4846088bb17842ee85df19ba102c25b845c89f317842ee85df19ba1b843d6821504221e9438286fb19d238d4241840b0822315c25bc4f91a9d086e09880dd0dc21eb42ef821504221e942f09355242a4a042fa937726a6088c11284b70e36086c3828ce28e3716649aa813101ba1b843d682150f4a17842df87a90e3628bc5418969082650eca6f471b826203743d6821504221e942f0871b1302143c59686a125061bec3b247a981ba176c2f08a0b0a1e33b435092832b4e1d96901848b0af51c6e37084830816104c2088c3f0df6353c71a84f985f6589c91d44b799c22ab46428b2f0b7e33bc0f2c413090504c60f28223046212dc09892150bbe17746798717249904c625b81e501e2039c11882230a66037437087af0bbe08443d285dd0e4e13e45068c01091215dc9268aaf0d9e1634961870b0c9206bc45c83a919121cec19681308b1b1284a7e84a889f34ffc0f244b783ca12dc27c856109ea1c7c11b85db01ba569c2bd44f9846e176c3e884890b2613d225bc1e504621f1c2798564892b26642878bae890716e4a1d936e83cb079424484fa83cb0374085c6d31c69037624181e501ba48541128223021613e42ed8495096e148471a44b79a261f44901871b0972185a241c1e5021603742fa85bd0b7e16649bb935325021eb42f182150f4a120c6328ca7162227a4209938d29bd120e0f280dd242a097c110810b0bea16fc2cc937726a613e494084830bc6163490e80790f5212dc6628577153512de2f1821504221e943738c6f16362a646148413075a12da2c6c58d0216079406e9215044a088427c85db25fe344c2908561261a1f422c6c1e501ba4854112810b0bea16fc9a984f90906178c2ed87650e2e1634ace87d08ecb1ea4287887081bb13e40f2810b0906178c3db87b50fee1d9428a80dd0bee087c11082630b2e4bfc2b28491107632a456f483b994620d628789e881bb042c0f284f90a2a1d943f687f70fe64a0406e87b10bc608442e0883518ca329c6528ca3162222c42878413170627a44dc95c5065e2fa241ac5e3090607943f987ed0eca042c3fb88710a1e1ea42e0928101ba20d46388cc511622e3c04b883a91631ec410883b91b1120d62f1848303ca1fcc3f6876502161fdc438850f0f52170494080dd0f620844373883518de2c6cae284132abe0cd44dc487199861b9c660483b8eca07943f687f309f24a0406e84830f62178c108850f0f52571441a8c71198a2fd441d832f21e520ee1d483bb25b22a6a41ac7b10bc608443738c6f17e62c6c197841313711ea64fa86e713e51d9627c867d8f721edcaf344958c26125443844f983ca178c2f084f90cfa1ee43f987f70fda32bc675850f106a282233ec1e52502042c3d685e3042a08443d285e10bea4ddc90a85990b7e16f412f867d193a319c6588b131522104c41d467d83ca042c2fa85bd26a613e42f0867d199a27dc2878ccb0d42198c362467d83ca4854111810b0bea16fc06e84830cfa2b7c36bd2030d4a1a84347467da67e1ea46cc849909ed13e60f2810b0906178c2f086d70eca1b9c27c85f5242a16fc1118cb11162480a27cc4830eca1b9c36b81e50216178c2f087f70fda)))) (q (q (ReplayFast.packedGroup 6 0x1c2c63f837107ba06b41129302890717842ee85e3012632ac06e82170306123c20c849d08c60fdc54a817f0cc61d1c65d92330a1e27ba1fbc5e30bba328458b85df19661b843d6821504221e941fb86d30c2e120c3828cbe883303742be87070afa037437d85e30bba024c65085e1195615f438b8183091e085c58b85df1966037437087ad0bb6085410887a50c2e106454a8147097e34142418cbf0cea4a32241c4830816104462582fb1a9d12fe54a8ca1162e1b843828371197e1d4c24187f5082631aa20cc5e30bba024c65085e1195615f438b85df1966060c2478d130922085c58b80dd0dc21eb410a82110f4a12fc0a28687095601040e5870507c20dac1b98cbf24c61062343c14519422c5c3708039034e072c3a9870506d60dcc3fa8419197d12fe2f085dd0bc6024c65585df196615f438b85230306123c30b8d130922085c58b80dd0dc21eb43d28687193e023c04a8099003e27bc5c484bf0b2e166438283e1197e571c3a98cbb0fea0cdc6359367082636a2343c1cb011e4ad22bec1830bc217742f18093195612442ef8cb30afa1a1c10f81cb07ee2a54047816329950fde2f185dd07ed1a1e2f185dd0126177c65985e11956060c24780dd0da613c406e857d2a65171e3ca85d88afb024c231c5e30bbe17746128cb28397073c0e5442b806e15f20c1c0dd0da6177404985e3042e178465585df196603742158515030605fc03c870b08fa17842ee85e3195605fc58b8041007600fc0d681b104ba096c63589ef22b60dbc0608bff1add060e2f185dd0bbe32cc2f08cab0a2a328454a8cdf0bba178c2f08cab243a309c54a8463162e177c65980790a2a060c65081470b8e36bc3a3858c8b8f01040b7446387520ed41d68463197a31ac38b87f50ea510ae2ee80930bc6178465585df1966037425084a30856171c0bf809900f2145433586870e15171e04985e30bbe17746598217094210ac68984a30bc232ac90e8c2701ba2a5423185c70e2e32f42bb8b868b8f178c2ee8a95162e178465585df1966176c2b28515044208c41198ca1028e15dc65e874724324ea46d74463876a0ec4678442b8bc617742f08cab0bbe32cc98f865f0a2a2a541fbccbd0aee328210bc5e10bba178c0498cab042e184c2478462842f085c33880dc842f177404985e30856177c65983f70b8e32fc2e2859901ba1b843d887ad0f4a185438592dd18d6118c10b84ab0c92198c3348cbb17120cd43bf89090d6d118e2f185dd012603742ef8cb307ee171c2e2870b25ba31ac2f08cab0e2e10ac3d8821109424f0490e86490cc619a454a8c2719762e241d68d88842f01a42f185dd012603742ef8cb307ee171c2e286150e164b746358cbf194216642f08cab0dc21eb410882170f4a124424e84630efe24cc416876f13de025404b8a9517120edc29e819a8edf18542f185dd0126177c65983f70b8a03742878cbb0d3a1ea436244638bc6177404980dd0bbe32cc1fb85c70b8a185438592dd18d6178465587170ede10ac2ed8d0b08c627bc2878cbb0d3a1ea43e844639a16178c2ef85dd1966071c2f08cab04aa025404b8a9517120edc74f837106de4fbc062811724d910ae04985e30bbe177465983f70b8a03748fc95290b8e32fc0e3842b0da61c2c30b92dd18d610f433d93ef1a9e27bc2318c4a8e3705fc12981ac8857178c2ee8ca10bc232ac2478cd10b190fde21585e30bba024c2f08cab0bbe32cc1fb803f17d90fde06e842b23f2178c2ee80930bbe32cc2f08cab0f5a085410887a50da6071c278871f07ed10ae06e80930bc6177c2ee8cb30da6071c2f08cab0f5a085410887a50e3613c438f83f706e6477497f43f784120fdc2158c4a88c7037437087ad04221e9420787811ade24e408288a108c50fde370820304123bbc129825708161e5c54a8c6b197e1e044968939111222841fb846106860ea41d683a3184d1c6e06e80930bc6177c2ee8cb30da6071c2f185dd0126177c6598d5f09e2184492b8d6a89e3344c2bd8596821751043c14093812619f40854419911610144b5410b8bc213c42ee84190216024c3dc80dd0e361ea4672850f140a039c9bf47a98fe21fac385471b8bc2177427884190216024c3d494450972185c4388ce50fd6024c27885e10bba1ea40858419288a12e430b887119ca1c6c3d781c702d620ea38dc10b01ba024c27885e10bba1ea420c94450972185c4388ce519d21fe46408533165616ec209871b1d7d1ea62a580dc8daf38ccb0444f18832024c3f687f709e216f4458944489e3024c3f687f70fe612de9fa80dc88bb098423344198126177c2f085dd083219f466e441988ba024c3f684b70e4e042c06e84190e1512de049845d0bbe17842ee8cdd0fe6338222ec67d012504c613185f682171b4c06e40938126122406e86d3012638d427d8231021659542bd410b81ba04c408584f482631224049c131012603742ef85e10bba3374664845d096e33a437e87671c6a510c25c86170f5217742f081310126332406e84b719d21bf42ef8cdd08ba1d9c71a94430972185c2ed823709e248342a784a0896f04c42f085dd096e33943bb850f140a039c36b81310bba178425b87770bbe3374458c4b90d1d21c62ee85e10d52143c502848b11b512de22e8093026217742f08cc90bbe337425b8b2b0a36071c3b2816b0f5e) (q (ReplayFast.packedGroup 6 0x11fc7188a8e90d310c443492a7153d21a621888d5148a21c44b3883b145a21a455093e31212088c1e388f114b60ca447148f1954221c44b3883b145a4ff490b8a7523d24e8494188f090d320ec51685b311aa29144388967066e193443449098ff211a2478ca8f0a0e4b82471c0d728c123663b695c891ab0f5c4388967107628b42378a9f0fbe22c455285b32cee1fe4550929711d6246446a8a7511af1044a7348d590e2259c9fe91e514b522c621c967890e30984a4883d710e252745504871948a520452d88b115461934195887125022a7a438d48114b61a64a3f8aa510e220ec516850b09d522c613094a091171fe4a424871907616ec516483b90764b7455148698a2223c494b483b886e4a9c12b84371076259c0679563024120ee54f8257086e4f8c550929d154a472c23387b70f7220ec1eb8869078e29aa434c511049e15b454e837f10d2035411582310f4203c42b28205151e11fc2cc86972d0921a6903832505ea47a4a4a856501a205a411482009077095c21b846707ae095c21b93e31542296c1988699153e4a745528a450c9a16bc6d9482d8af2259c5358a4514b614444344819854e0aa47b947b1942243223d7c7c10f9a1ee49069250879f0f3c3d6c7190ea51e968a08fdb09b245423c8d195099e466a3c1c783268e42d23c1c4cf09b242b23c0c7c726e20e923b7d55d04751be626c84d31dfd0fd61fa8fdf1fc6132c7f043f587ea45c4267916e87eb13641fa46d794da4b0c1bb4687847604e4a5e466f8c4618748ba46518c363d82318c731216d0ba60468259019e0ba2300c33b0d1d176e1dc95228afb2aec1db8c96882b0fa41ba433b8c2219aa174c121297a4a3cb2c4285a43a434c943411b88aa1fdc35187d08207114c0c0955501871c641d140a186a20e7a029c1c30401008e04c81b0800f395c003857d060a35c422a84510afa370c76384cf1d99001e72b80091be60a94003845108aa113c0118e431b8619ec1828ec705fe35c4050802d0186014c74e845902062f32061c02d00120a942058451044a11542278db7260207641388adb15b2103c0618aeb06721a34573405386c639f46b8802d1cae0024152827110922154092811b00a60dc43658ede82370024152802d020709c414280c3909a21bc42888190676103406140539ae2395c0048451046e089422a8b45069a00347578ed905ae34cc08d80ff1345008e72b80091be60a94205845108a611541728309017654740288e7d07da2eec1c08e9d06e23b7c31086cb04e6212442e812515fe0ba2003ce5700123acc1818e430afa001c699804b055e0c1c6b8802307ee37ca003ce571d66001c181857d1c8600241838d711be6014c01682a51d8e09b442e884904e1001e759800904f63b64003810305b50a160828ecc82070c1c6b886311cae0c0c2be8e431be63bdc1b78849109e3b7c42e890505da182c1b68c131b6d001e75984151cae002476c82b11d660c0c2be8e4302063b1c136885f10ba47ec4248df3000e238a081c6310176395c0048ed9056218b46858451046e08942298455089e3724721857d168a2d0c6f980fb005a238c424884b10ba21dc176866f02422d1cacf89892b121a34081865116a60ebc3f0960b2c11014e6e48df3005a18c40048e57050a014c24e8ec2850b390c004857d054a0a122bec009061a390a25fc249049a25b225bc3cb2701120e81a8fa703ba3f3a143c62d07020ad432a88fd10aa0494143800d069501d670680750de6187424186d71e321acc73840758d0e3b5c25b80690d0e3b5c2be8f1900ea35d478482350bca089c2f591cd09323bd427385511ba606b40ca8e4c80eb1a1c76b80750c423a3479440758bb63c643008d4d004e12fc13a8851102a01d40838e708c031a1c76b86b10bb6180436bc6871dae183c329890310a609d40188e611ba5176e24186871dae127c2ed8d4c8d6f360443046878bd615f42f3868724de3c22343c4cb1e31180624f86f28bb70aec738457d9b16359478484cf1e3112fe2f485eb0096013471c44b7893e3532241c6f3057a39c2231c50b2ce10fde04f828587ee18042ff828505d90fde13a83f71092181c42e82ec87ef343c13a42178df2185a10ac4550d561f42108c255019e081a0f2d30d0d89060eab192c6821710642fa87f301bb1b4c2a7870a8127060c940809301ba1b843d685e30bbe085410887a503ca31a410b83f71972042c22f85fd0a9612da1fbc79501b9042e12c8b1504c627b42cc84130182042a10bc5e30126177c0c1928118d2037437087ad04221e942fb965f1e3617d41318a93162a1fcc3fb87ed13da32dc65a8cb906720eec2098e3308c907960c18d93012603742f185e107ee184c10b822104be079497f8b1283cb4bfc0c184192502024c06e86e10f5a178c10a82110f4a17846338cb11522104c0f28c9d0b7a27741dd86d687ef037436980dd0306085c10f84191a26185c1fb85bd09e110663f685bf0be90fde2f087a5042208542f187ad01ba024c0c1821704be089494086e10bb61c2c3f983f70cea1f4438b8c9d18ce32c40f28a9087ef060c3f9825904c6089404985e30bb61784589897d0e2e143c3e8869d1631085e90a85f708be1e442de870a830717842ee85e3012632ac06e82170306123c20c849d08c60fdc54a817f0bb61b4c2b086170906) (ReplayFast.packedGroup 6 0x1e543cb906327ea59e43c787950bea467c22c9451091253da4d1d0d323d24d24912932a93031e54347495f8c2a1bfc3474953878e09749e994c892a31fe499e494d8e624542499c7f703ca1b1428b892d8d42593247bc7f30e2e1d4a478d1510a7644ea471c0e50649235e122859f0be1084e2808212850f1b2c14348bda55a0012435c7232afd1d662c58a6c8d73122446d469585ee487a349c04b056625422e0c29f259e01749034589825e21421e8c25f02fa0f44a8543d58e320f52239c1730d26536a1f1c3e3299110ee12080c127b5079e0dd841103cd0e0e1619550842308444cf83391701084619a833713cd07a61868eea80ff10ec108847307062aec03f88c515160cd4527939503d24bd42c441e980fe0e0c55d8473118a2a2c10880e5064a0cd452782892b8a2adc0f4850b114616c42c4c8f7146d11ce1c18abb11e201fa21dc43f00fd0e2e2f493ec87071a3403fcabf00fe2adc1c18a8b071625c421d8a370b66104c2c480f11532141c97088eb10664bdc23945898b660844903939305ca50fc53d443b87062a2c1c5897100fe2afc21d838b12e201fc55b80f11532141c1c18a8b1d0a21ac55f443b9d0a2adc108939314f61d74207850d0b5e4dea1c5c38b270a28da1c5cabf07062a2c209807f156e16cc10880e5240e0b943ec93951e0a29ea1c1c383290225c21c1cabf00fe2adc3ec93fd14f60e0c4758919117a235c51b4383a7fa01fc55b8383117a28da1c1c24f157e1f642d992e1020a52a2132c6d906bd01fe03f8971157e0e0c55d826515161f6c126838b087628dc35c841325ee07aca548f3b156110ee3ac897087170994a1389711516093455f87db146e4bdc35c842529510e0e19c838280ff179455f821108aa0394131920705ca0e2c55d8589254e2a2c19a8a4f272a0bd453d840f0876033c03f94048b13102c10880e5240e0b949ca8a7b087a10ee55f8a370d724a6c8f38588842310ec55b821107074a0454542118422102c3518abb0d5a2a64348838312e2093447643838706061455f43838422102c3518abb0d5a2a6434885010706293c19a90eb087a25321c1c5c1146e25341c145c188762adc3568a990f821ee44af8a7b26e617021c1c2110d462aec3568a990b7614041c1842514f50e0e3568a990d462aec3f282110816178c34894e7125a24d449c888929d6243445093b50d6a595c1c18649075255e453842118d462aec3568a990d2a2a2c3f288e3157e084451b894d082616ec9c78ab11e7629eca5494e7017624b444493f7061123b619c850921d508463568a990d462aec21d8ab70d2a2a2c4718abf0f821a444af8a7b081e1404108833912e2033c99b85c192ba2ac2108d2a121d62ac412685c1038e08444b848e388762adc3e087b911c6173447648e38d5a2a643518abb0a021a545458a370d563ba4471895325e9238e51b869126d60ce40c289708d2b10ec9538ab6887710ec55f86950b5e24ca34ac6950bda102c4718431151524ce34a86a315761ab454c85050f721a4491e824504a228dc9998a8a88771a543518abb0d5a2a642828691087624cc91e824f04a225c44628a8a926710ec3e087b90b3223b63ce86d3257d10ee4768a370d2a17b4205843b11c62a2a476c2450d2a1a8c55d86ad1532141434885b124791a5634a8933157d1a563518abb0f721a544b88339066e2a2cb3b8a4e8d2b1a8c55d8695149e0cd4a3846958d462aec3568a990a0a23b451b898128c64b8447a88a111d6246441985b3048a1f8c14488d714f64ff4545841312561a544c4c4250611235e2d988d693030b94179883114f523b63518abb0d5a2a6428285ed0f821ee48e5895f151629ec74288ed12fb103ca4d49338d462aec0c288f192e20ce419b8a8b29ea293a476c6a315760ce44b88335149e2adc2d789cb157d238e55b86ad15321a8c55d85050d223a14875486b90d62adc3acc75915160ce4a138aba90d716bc3ec85f111d624644358a8b117b095c21b92c527c62aec19b83d7149d21ae3ec85af06720cb455d8a65087a21ac53d840f29cd21ae351895f27960bcca39876d0d8a18ec90f46bba472157235ccabf0b7628da220c55508f907a62858a8b04a21104b3888ef121a23ac45e883303d11a5654580bb019e253c239cd9f1b4629ec55884251e7507a6498809715160ea42398459065e047c53280bb019e039416c894f051607a49f493a5028a5392239c931012e03d454587e50546047c7bc80bb0002205c48186bb0d721a5427144418bda2a2c2cc85ab0b5e16c44358473157e253c0e3816b08820954102420f986e2aea08ac0392d19043e087820f02292106225817310811676285859c91c3267c4ba85b91325235635e89391142595c5c0898f16ca4d0c5bd48718a7214dc81e486999a6328428489fa907720ec55a8501152920ee27f8e44905b002468d82af1bc913ae11282330359138638e8353074d0626218818915461fd4166c3db08d106264348aa503121a34550418990d22a943f7843111aa291441d8a2d10e2259c12087dd0c9a0cdc9538a9f0a220624234846d0752088c2b68a9d0b62373427585f1151e1a4447688eb2412216c45e827b059a21c44b3883b145a122427e84ad0182249c270418990e2259c54f8511148a19343ee8a5b249e238441689110e46062490e88cd249a))) (q (ReplayFast.packedGroup 6 0x1c9c1a686c50fd60fd48ab8459124e14cc27884d927e23f92278c53327e245fa22ccfb509b242721f9c64513ea47a20e7c1490936005401b80390d12073a1f8c9990af2256a1a4c1e720d60ac485042e98fd61b120e7c2e906f2073cadb42e98da6185c0e7c48b039d079e15e90de839f13141fa418f893a1c9c02d818f283a1fdc36286750d3e0d3404d95b70072538c986418fa502052408489cb031e073c2bb85690a7a14d45448aab0fc2122454b81e725022a2405d850312de025c9a982e9149a1ee43f68a35064e2af4121943d14c64e5453c41e7a2fe306482241cf821205240c78037039e166478d85f70232135c26880d3015a45e20e7c1090292063c01b81cf1e3617dc8bf81190996034c056917a839f272c0848149031e4a040e7834918f22a842b882491996122465183f126a60ba43de81e687e327f428183ed924e42721a4c5bd124e0d0684e84cb1a42426a177d0a10e62428a0f3c4891946336c9408c79006e02ec2f2805b00d22c8c2eb954724ea072c44f89fd1072045c08c935303ce08ec3da8c5122ca47ba0e7c037250217243f6936326a6034c7b58f2b077e10fc4a3837c831f126c24e83f50cf2455c0c784d922fe460439889812305063e7f38fe50e6226047f441498212272c24e872702920ae44f68533039e063c2bb94b7149a4a0404b82ef05b5063e02d8099012a023c0c78573175d063e2f6928104be48540c7959f0f6e1ee4a1c801d29310bbe5448193051229620e7c1cf029204244f6849d0e4e0bbc04c8091012e0b6c1a686c50fee1fac1a0830713da14cc1a4843d0bb10d2639c85730aee14d4807896d020a470a1a0c49d0d8a1fac3fb853306920d0439c853527e2467a1a4c05b06920dd41df801f07d7056406943bf8192234a1a6c6a3009d0d2602d833f8c8a59a41a98359287238ba177c49d067a0ae402d82ef067e191486986a30d8a1fdc988922506a659a21a0c7390f223fca19fd287125a1b143db87f727024c3a19ec43112110bbe39389312b4215cc5bd83af16b9073e0a482b9021200d43118275109a21bc427888713da272c24e8727081611642b98577077e0dfc19e82db031e242449895a116f5063ea9d9281175d052639c8149093a1cd40c7836b2189063e0a48735021212740c783692189063e24e90bd06fa132c26c86d5216e3ef42bd86790916495a0a4c49d2126042424e8149031e1cd40e78099217a407c86282db0a7a065c1778645075e0624380857b061f132c85b41cf831e073a177c12d0a7a065c97c86031a91073e80f812d0a7a065c97c86031a920dfc1c091e920e9063e39a90c506e642aa0a4c40b06ee052401c84590816272c24e8727031e073c04c82ee8313062454042ef8aa64b0ca8f92c51b2627120e7d1e9244a51420c7c45905b641d41568381031e4a1c1d0930b2a0e06463db87c70d89063e2058a1116ad052620583748213126c24e810921621274084849b22ea1cd48db8149231a0da41b9915d20ae04b40cb803105721cd48db872729c22144414814d0a6614e436995252365052624d849d021245d439a91b713961c9c205814906ea016c3698553022a514496181cf091e5494278414988b20ae424e849b0e6a46dc8d7805b06d6415c0cb94e1109e2134443886f077e0d0419e81050286439c7fe8901006e144c885410989361c9c39c87370e621cac8bb810906d20dac8b0909720820af4a70884910ba126c8b880311a46189436a86170cf6052488192b30cf245ba0a4c49b22e21b540188d230c4a0af4a7086170cf618b486c88511052212442e862706863a8474d8e9f000e0fac8fa839b031e43f41f983f111f215ec33b867522de1f44136878f061e38b42998149000a064410e418f83ba45cc2a595248293063c0948e188213181413d849b0e724564398917722e2272c24e90970cde0af4177840b06e64104018812d04ee348c4248609024a0d2c1a6837f1c5e0c2c15e803104ee21344378851105204b439b886d067e514c08481051c6e052423085390f4d0bbe39c849b212e0af424e866f0c0a19148ac873122ee45c44e5916104e62124426884b10ba0494437887703fe181c30482ef22060c147ef810506820cfc185867b21a638bc30b8099012e0dfc38086ff295e103c1a442ef87da2bfc177460589361ce48b8849d21b2555c31690970cde18140ff405380b6070c9f7805304a6026a508d67908d2119c96287b50ff2087c5788405182a104461c44bd897a480a4fad4e90c2d0cf61bf83af1c5e0c2c19e49cb893612744e589f5235e1ce48b849f593961ac439389f50c9a1cc439c9183213a1e64299853527ea1e548bf49f59396127439391810e6a471c85e89ed0a6614d4a9991c29397126c24e86b3139642848ba89f5230a132c26c917d1bba3f9a4fac535124d272e24e86b30936272c39a91b70d621c9c4fa85330ae64fd43c787950f2e17d4234918d08b253dc2448a2493eb126c24e86b313961cd48db86b10e4e27d48d985ef0936127435991b30e6a46dc3588a1109b613347fe91a9060e545cb3c918d0e12116463b4a118d6646cc35885f50fda1334a8b91a893eb1e542a593f493971cd435986b1093a1c9c4e589ed218a135c26590b72a2e1e5486049ed85722776311862e939714cc29e85351396472426584d92382377480849cba7ea) (q (ReplayFast.packedGroup 6 0x48c2600c337066a5aca5ffc96f0aee296240fc211103e0cdc19a897b12c627244ed823f028e255240fcaa90d7a091c49b8939103e2284b2b898f158e143cabe4a1d8a2a15742cc85d5242a1f4c4e9c9d30422283c55486bd048e24dc49c88971142595c5bc8b6527662dca507c337066a19344ec821313bd274e4b78247144a06e44f18c991616322c06095e283730ccc4e989f1141e06e450e4a25976e2df45128ad0931347a486987b300b60d3c4a9809b006e0bcc4c4495391be47a43d9849d00b6023c1e58953264e0424a4c819114f5237e02d864523d2434c3d9801501d2026c46f8b2c92a70f2c4a9825d0f6e494a5a2c33513b52cb695f86170cf6481a4fcd0d323d21ea6a5b86a30d8a1ea421e8e028fd710f410445a38f664c1c869849d00d252dc4a885a30912391c53789ed0666477a2d1d0d30d461b143d4932b0ac647a439187d312a225dc3f586451c06102c59683a3075259a4290842514de118444d8919168a2ffca57955b13f225fc4f489cd0b4606e25ffc07f142e15d44ff4b4586662d145fdcacf171249d45d94b3f8ae62cfa596c6df2cd11ea636987a892df25bc52647b380b6023404b90d317522cb43d9801f28720bd4356860526552fce1b683088f67025c8698bf32416016c00e81150c8a1ecc5fd936506062f3a5f9c09721a62ea45f94bfb812e434c5d486ad17e70cfc9954b2d812e434c02d8b2d27492fa60e182550476048406291ec97c71c64a604bdd8fd21d4a5ddc57119252ea633a867b26c92e3e5258bb116bb15dc5ca4b45967e15d42b9807e967f29142bc8b98965b016c322928b01ca115408c813c95f7142c287850113dd2ade6228ab715f6104c6304ab7881a2cfa329d44b2c362ada317c62f235e343482f462f8c5e4394829862d006234f2317c0350c5e09d442588770ca614f43169024963b2e2c2838bae9627056421e837a95ff17a409e4af1ace6314c577c57103252b7e0a1886a957f29345da857106a221ac5d04abb84461ee49034ab790120c82558c10914f5144e02d801f0856144a557c7f326ed2ab62ba8ce4955714f44ee496f92de0ccc5444aa992b6290419c8a4c954f370c2129496954b1b4c29744bd81d612f237bc6f70c2d2a8e2d791f0879f1fd41e74a9f920255c45da4a9d98a6064c54bc5771ed52a4e5fe8a81832615bcb394a7baaea29ec19b833513c929ee50d8333192d29d611181ae94b327f452c8b9694d729ac826853b20a129ae29e853f231d296ea25880894b30ccc63c4a2d866e0ce45ba4a25849215dc1068b97113e157428a88970b3250cc5d44a15a9aa15bc5e94a1197422d2c1978b7693db47dc68a49cb8e6e567a4e2cb51066226724d8c5730ace2e8a4d4d0590a6e4152497c1c90809240604b8095149923e60848bb49157190438b849690df07fc9ef8ef690db3f2418682ec909b4ca417a831e90731cc4874473787b21cda302d28f0c091e9e1909349063e0fb4b26833f26511e463f881e48ddb1bb4194832713b51bb65ee83331351162e2c585d4868318cc2ea42b1893a126c353958f09b2135c26586950cf20ac415e82a521ea1bb47e342b1893a563c24d86a709961a5433c84d706820ac4376907285631274ac7849b0d4e132c34a86790682135c15886ed21811a9e353906d056242c2353c2bd054a439a34ac695057a0a948774695a16e0ac483745c58a0631aa1f9c61f2a210fb630a86948683563c26c8fb105623ef20c7c7010d7505e649787910b89052624795a28213127402d89cb021205240c78099012a023c1a083ed0d1205e4869834882f31a8ca1c815502f206bc1f984f184460c921f6c7370f2217141f6833309e21ee4353863d0d5a59343d3857326aa28523d3d5a313f913c6a1c815502f24bec0d78a15044615b419284f1140d0fb639b89e307da50e40aa817925f606bc64882230ada0c942788c8287db1ee43568c6d07da4d5464843ed8ae6141c1f6479186520c9c4f145c593620ccc5f14341939604240a4818f011e025404c805b0682266c2e2959f0e6f10c4a6445c58b8a1ee43568b8b0e6e4d545d747378ae6141c4ee909c8b8b50e40aa817925f606bc5d782230ada0c945d084f1a3d20d361a89224868304240a4818f011e025404c849b093a1a241a0918109b23f9c26b834d0dda46121a0c68d2b420d0427884d90e6e3ed2278d09d0f3214d427883f486831cc43938307068242748c187990a6654ba1a0c7270e6e0bbc26584d70682426c84f80ad01a605842e28e2d06e91cde3cc857326222664244872b8a062e22337c4332589073e15e8798831f073c0c781490212272c24e8727296e14cc493909d05de132c38495172135116649384588c13039c07084c48c0b123c2448617067e52f400f85210b93357405c433f891e0cfa289c0a724050d368c084cb22f90cfe2928616839f073c393849d00b6144c2e48097069a0b6c3028f2b2b0a034c19f830702b20dd2302c49d0d8a1edc16d864500b638bcb1b80ad014e480c24b833f2449172628981cf093a063c0a4810900b6026c302932106920c142e4906b20f20c3451d86078af22d32302d0d323d21a8c99e8f2b2959172601a862304ea2144455860508f1144e0c781490212127428984590b920af43cc86058aee15cc52545c9a30213647f34513893a063c0a481090936) (ReplayFast.packedGroup 6 0x127402d8281125a4efc174832d2bc90ba62b68b4a8503122424786890d1a56840a496690a4235742e88573170652c45c941eb8d1a56845d987d503d62d341968b7b277e1fe4abd892d261a4cc456785210816030412095e3174d07ae3468bb30d12512c4a886a3289a48dc5c48b7b06060bcc2818b6b067e103c98890a723121e648cd417797622674127850d02ee2544174923716fe2ee43f385af05e617c45b788eb081e0a020bbc99d0a1a093c5a8832d01ae1a345bf8bb9277e1f642d786910d423c945c6410983720ac402d8069017600dc0bb809b03d65684182868d246e04245dc899d16a22ec43ec80d7049e1434551410982ee00dc02d8109038602a4069410982ee07ac24e84f10b061b143de87bb060e016c01b809b0a26149c08496108a4f034c0af82048a2706e41829237093a1b143de87bb0d1a016c01b809b2b421ea42458513003e59a4293851f0ba1144e01b801d0a251ea602d80370136181c084c1a10211181eb08959a8b07016c01b81770b06026a278c1eb00b600dc0bb809b125a13c42c1c1a9021113c60bf87cf0f9a5844b2941eb83720ac40bb805b006e026c18383050f4e567c1ec94c882ef014c0dc82b100b6025408c811702ee0c1496384f10b0607ac5268baf274a4a049a987bd15fe1ea20f5c30701764fe4a0e868d12ee271c5d98b7b159e104ca5585bb03d62dac6a78ba68b0756645da44f1822e4b1c18381b9060a025405d8053056213c45da8a4f15a64fe4346824b0b622dfc5dc87e7082652ac0f58b6f1a9e2eaa278c117258e0c1c0dc8305012a02ec02982b10fbe15e44808a2127f21a3412285b114822944a1e8413147e07ac6a78a4882ef0c14a3140538372014c0bb84f1253e518a278c05302ee09840468095250206e4158805b09e22ec452586070b064e92303ca4b17620484a5e85838ae22e7c28c8b5c89e3014c0bb826109e211b43da87d3118a025422781b90562016c23f858317722d4452786990496181c947950d02423a8c06a8b8d0a0a5a142cc85b323b22b4a303c24b01760c149d280cf15a652ac4108b6e8b07014c0bb826109e211b43da87d3118a025422781b90562016c2bc8a510b0602ec18293a5019e288412294ab104228fa2c1ca3b08fe4a3ca8681211d46290c28293ad118e23a49709563144113c6218805282ef05dc0dc82b1138a014c940873703720ac420ac41507e20cc4303441594760cc44ad417780a606e40bb87ef00b61a2c45c8439013611b401c8223064a18f477495b7178505de02981b900b605dc1e3858282ef05dc247805300b64ff439b809b006e00e421883090cf61052276c4f108d910568fa867106f5084e18187b9064105de0dc944b0d62016c371849680a706e435881770426105433d80530d1d105602d858328960c7c19080e90f8e593456f801f011e00dc5e28308842710540bb805309da0fa40d4808f03720ac402d821311be0c143d342138422512c23f8303087a0c7c190822b01d24ca43dc87c12c9a194c90a83412746084c19c8991133252c44cb48df8d62233ea6783088f6747d41bd44ed8d622ac420ac1b902ee512c02d8095011a518c07282f506060c9400f964d15be04e40a1841482ef1ac40dc82b100b6567c9e88095011a484c0bb857114222b7ca5e93a50242098c2bc8bd282ef1ac40dc82b12b3e02549e883e90211014e35881b90562014cacf93d1012a484c2bc941117a5014e3d981b90562016c23f944b0d16207c46488df07d2023c0d3843f0f4e24e41798305064a50e402980d512a6123c4c4898f1322262c4c68975132a111c2f186970376090c0bb88cf09d9262619c8b7716e62d945638b570bc205dc71884490376090446749538d160cfc24b49398d16512c31e964d1dd20cfc426922a91bf1ac455848c98a1e14044c8481fa896016c046946301ca0bd4192801f067e59323d9c6b100b606e43d985830796512c158868b0eb6593419280e514f62aa440f831a8f671ac40dc82b12b3e1a2c04a921327a21d6c3d4c5711421190632083a52cc64ec21adc3a1074a0d6ca86475b891e1c8cadc4583a8964a1cb268497064a1904a1442e98d460ba2109c583131e277c4ec84af0a02084c15e90b48b070cdc5b98b791c621d6c2d284af1192160a2d1caa9066e0cd44b141b991be47a402d81b9011e0f2c4a9839b293106e68f490d30f66191498381b908620f1c233837504460d4c59641b98f5206e486986a3093a1b143fb87f10d62191449c895f0b4524e63d481b9093a1ecc98386451272257e28b96689273434c35186c50fee1fc435889f88f5306e486986a3093a1b143fb87f10d621ecc983864523d24cac9a483032cd2380c38087a90b4523865bf8b6f081e2ee218dc95b0ae226520dcc7b3260e47a4869864503720c6c1818e0312be2cb2466c6ff27e9207e2b88dac83731ecc02d809b006e4c1c4c491e921a6126c24e806926920c2499581b90212489453d83690ea106e6869934926560c2421e843f081647a41d483cd06de29ec40f92070f7206e42cc85f50aba52dc4708210837323344b78bff144a14540dc967f13a5233623f821113922aa435e8247126e24e446688a12cae263c7188b7293931f7419b833512f6258c4e4823f12aa051c4ed8515141d207e06a8223143a2ffc3ee8211103e238660088e10672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b460498f00957f024c77640118bbe00424aac41112a92ac6122931a9553184cadb4aa386623e1a54fcbbd11b5253e22b894e94d71c74b164a598e3a48a2524c5b726d128b60e09658944b0eb4a294a1da692551250ac7b120d242041598f549423039c90149338fc624ca507c221074d09a6013826893f317f42ea49d3864e090c9de446b844211aa4e5c2a91ee9209612688248b0709042c1488d8a1616c49af47e1a9b622349da479f82ce0de23c4c7e10225038e12d80e300fa52ec9d2941481c7047c99c80e327491e1e3c4879f0f0d08fe11f85b3032e516230dc7bf0f6e107430d8404932b26744ca856d1331272631d82d525c5265e9888d7a93231a8c3c047158e2a191a4c4c98928aa451c265913c931345148a684d12275120e241932492fb3fc48cc81db209d25be12285b10a1a03048f8417982f2567a4a9ca59145a2d144c945a38b4625ba4a8c50f0a02259249cc09705c524ce127851127b524063f88e1c91f31f1c9b248eda1163cbc89d47b190321ec21e0c3c1110b221442548df8f821e7246ac719074922ae8ed8fe489cb1efc3ce444988921f74272488987760924add44e58d2e1392320c4ff0c8117e63f685f8870b1a6c1c248258d2e23b2011c3e70045208612f940e903f134c8cb443b8a1e10ea0f1c0c103c5044606081108fbf0afc4ee47a9a8ce4ed23d3c6232a991e6638c83a087ef00b41fb4711830a4d9235ec7f508d119c63f495ce837306e457c46418b36564a317c397053d01be0378f348c37087c23546058fde108cae992d48b071f5c2dc943c8a4f0bcc18440f181e24812289c25302c20812283c34f018510ce12b8433040913c6285923c87f747a4a25435b87f60df21a4c7930f1a1f42174c8250bb10b363fc92bc85632d341968b7a85030d3c1d3424b8dc20df2109c34f0e5108362cd85b10b562c7a0f5d3a30ba9079e2d9824526f506e60f395390691054e2d785ab1735014e0a98053093a1fc414086c482a7014c24e81530d16589c582415383720ac40f582130496054c1088bb682a706e415881eb0426092c02d81531552023c3d381b900a60ac4109824b03d6054c554808f00b6127417a91eb003e0b340aa820c859b115419281410f9a52940d4823a841b088c6de415380b6014c0dc8213289622ac0f5824b0562126c24e818d0136005c01b803905020c8419283030456088c10082470446117c179830305ca063410687d302a61d441d482cd05d2104caa742e994d6118444c889b11122464a4486bd067216642ae8992859b2df45bd8ac72a9216cc46a415384620bcc181867b0e8a054c1d292730c260d7c1ba420d8e961d4c37083a90e0e08349898b7a841b083419c9502841b2664106897485031f1c3dc86750e961bec43d424b9752207a109c1eb00a606e4158959f012a484c1098675082e2854508421383720ac40f5959f011a016c1098255019e4b1c94780e12cb2007a109c1eb00a606e4158959f29aa2f4c10987d9012a484c125847f158216cc1408b7d168e1a6450a8b7709122dcc282961c850306e4158959f012a484c046805300b60a041d483ad16be1c641d292870c820d6c8f684bd092d0a06209959f29aa2f4c2d988a30ade28442448542841b16cc10684131aae226a109cb53176e0cbc5c041eb80a605de3fa84310599054e2478670821319d433b87d080a706e4158817700a6054c0849281153d042608481b90562054c04a805302ee29345da808d0936016c5be83bb0ae22e842f481eb07d2114c55f886b297a0d8c1b28be9144907ae0bb805303720ac447c410983720ac40a9809500a605dc5268bb5011a042424d805b28fe2df41dd857117421224345875b0c0a0fa440483f482ef1a340a9941d03720254158817703d6292c4f68577091e257c5ca41eb82ee054ca0e81b9012a0ac4278417782a650740dc9321012a0ac423f8bb1149e2ee45a8824b0fb216bc0bb8b8d091227b20bbc0df0d3656420a9c10900a606e4158849d00b611fc0a9808f007207ac346828102ee016c24e8153093606e415880530212023c01c81eb00d21a34140821305d213c64f68b3f091e257a174c4f114960ba45bd44f1a77e55ec3508acf171203042818ff920163eec30d862e85d31a3419683bb169a512c90b923717f608ac111830304010a0649985fd0fee096436285f503ca24b429085d68427127402d895b0af226644998577132507ae5268bb5133607acacf92812ae107ae2bc8baf03d6087c11593dd242907aea258b8b25022df43f081eb15a2084c111831f05e60c0c5ed871084274a045be85f7242a16643dc87ed06422edc17282f308263c145b641eba6ee0964109820082a7042402981b90562016c04d81eb176a0a045d792812cbe097c5be959f0b3248543f087b90fda0c94a268321176e08ac17282f306062db42078f0502a62b42140c05b03720ac40298109013607ac1408bb50fbe266c127806908fe15b42b98ba1172e123c244851717160364b128bb70b5e5a148f886910d3603045a78ad1289a094c0e19658850306e4158805303d6266c02d809b0a0e2e2ca2589ca83d7016c04d81b90562127423f95a102ee07acad08999050215b44ca41eb8d1a016c04d81b90562126c24e81eb049e0ba4a258951246e583c17982810ada2ddc5d28b690b5e25f2174c1b90562) (q (ReplayFast.packedGroup 6 0x32dc008c0111a8508e637984710ea904760d5811d086614cc11c4433800601d411a85e50bd2089c2f389af199206b211cc1ab0866000c03a891d000601d45fc823909861ada5fcc0030a9201d248ec3710aae247235bc00300ea3c2c7718ddb0c464be471086b6923b384c4938ee28f874b042514433886606aa258c7c31bd510ce00180750bd2179408e8235044e3b940d689af0a9210cc25887c39b3637dc0ca83f289630474219800300ea3b942f485e5046a089c0d689af0a92391c25884c3832a130a258c5e5023a17a411a8227035a391c25884c39b76322c4ee44b18c4217942f48e47025a0fcc65895088867000c03a85e90bca08d41138ee5035a26bc2a48e471c4237ac63389dd0576394208ec7bb0f920f341ef811d0dc212c43a586030d8e1f34365865f199a10cc0ca8cd10bd2179c71085311b22387a219c5e90bce36aa08ec727000601d408e8433123a0dc4709933f0f8510ce08e83df07c2065421987470cc6322479044338f761f24379874b17f21c1c2388a44823b000c03a811d04733c2c709411d800601d408e8371267e32d208ec53307c2000c03a87bb0f9224740ca8d79239a365408e8ccf0e9504768e684c30472089c2f5874708663c4c790811d1c7524766c687471bb512c639387bb0bd21f242f386e10e962404258891d0a663a0248ec65f123a381c7308c891b3524761ef83cd0e4e000c03a85e90bce009c31086f1123a214c13a82bb0552386c14f801b0a9214aa258c6e1196a00a46fb80270c421bc448e8853096209d23e1c0270f863b8a65ac00300ea35e465a8ee51bb532d66bc800300ea14ec7728dba8f872774258c2bb0bd2179c73c8cb50d961f0a0d5c227046a33740a281ab0962337c750822f800601d43dd85e50bd21f247858549045d337e00180751e16388475883f31cf533766668db099a3009c1548f0e999f1bcc3aa8caf995e2182666c0031dca01d247fc8ff122d331e11a85e50bd2089c6634cc982c2174a663c1b3135d32fe1dc86e49973132c6e34cb79a6e49c46aa4cb59cb649c473c4cb38bd2179c93b8d2a99630aec72d4caf902225b6013804b055201da4b4c96d12d215b44b844758bca17a423a8997136326c45d84ca98bd217ac64cc639092d193e307864e99170aec6d348bd806622f263fc02d29fd1f3636587cc986b17a42f392771d111f367108dea8f8749dc72846b7825a3a5a259c3b91d2912c60ca81971a5d11d62f285e9132e2e62238c27b1e3e0adc68f443388e23bf2137c031186908be3a789ae841705ac21940039aca082c645820b0006359463f849f1a823c0c6448e151b8d082e26884cd0006082c24f8ed0841713442668ed109aa13346c2826f18fe16643e68239044e39ac09192070416133473584d51b0a16643dd85e5044e08bc2f3868b060e11b45fe8e61040a2cd2105d1cd0f8608d43dd85e50bd2089c347830708da082c3ce8e872a8109be26a84cd060a3612001cd65000613342688ed11aca000c26684750de6183c3dd87c90bce17ac7468f210e9618643988e611c423634745826f0d96246c48a8847096212cc65b4003991631fc11c87bb0bca089c35b86110c2a3c0c26d8d7f000617bc183846d1cc62cb45e9809717f9000e63f8d411e061bcc2f285e90bd612a423f932b00060adc648c2dd0a85322611a85e5044e17ac0a28195035a20ea35bc6f30d6e3c0c3598e628d6f31fc2cc87c30f761adc6a0803b1e06136c23e868f1afe0c1c2a7879c8d6f1bcc3078e010c3a0b0c35b4c7f98fe3782641c04b009a000a63fcc830bd6179c63f84c11912322e76584d71e05322673182390bca17a4113849f1a82199c3318f030246041c70082bb1329320e26884d5099a1f3411a87bb0bca17a41138ed11b0a1b1473591cd0cce198c24f8d471c0e0aec4f68551035931fe30886152cd107a642a81e898d31b2c633ce211cfd300e2d78c0298c327ec9a8897e98af2e3c3a74b6d9d5a2db230dcd39144e103c514446b878e186cb0183a30f6a11aa0a8c50102a1312e00a80190166026c0d49434988b00dca104c3f8b5e228a5c7c6fb0c2d060e21e8182967f2e3c59f8b99187315d45274c31a1a64872614cc290cc62a462c38a990ada2a422c3c56f0b0d30a66558a950cc6511a613c35f06c2353a278c69909e1309635093aa982b14342d7935e98271fcca6941118b6204424d7c9b71c8e26ba600c0631db923ee32f86168ee71f8c9b641d183a21dcc21288fa97ff16bc23144358fde1c2421a879c8407070c1014bfb84a64bc41004be987964d724a2d4c1128a4f349444bdf8a22093c9a045098a1254d25edc63b0c72019c00f469b8d3659925dec7d728b9240e2a692d689e316bc27848178886082232cc6d30a9e14b232bc6b3020e000440b89030bff19642ff8656976f00947244ba18c7a562a5c9c4132a8e4ee43c34b83a51e02e25bcc0310d9653fa5b6c0091c1e0ad46f64b6b8f821b12551c7d715452da621693d490330a9440c47af8f9e1eba175c03505d5141e1e68506905b3a94416490f805a243a328c6230ca112fe12884be8237179408d40a183020282389c7132b511a963f38bde885310a48f044bd8d4a12f25afc0931b952d760498e6896a7024c7674b4f812635125a3c0931e392d160498f16963f024c7254aff8126381257cc0931b05) (ReplayFast.packedGroup 6 0x33b6398819500fd33ae33d861699d300740c54ce7876a2a1a671c225046e048a399c7330e721cd48d14ce184a60802399d16d0e6245aa143c733050d337e61793ee99bb077456d4cd59fe2041407f8f8a999f08ac11187a1040118be321862e999b09ec00485e50736042430b4cb1934232c48c44cc980365612663c22b0446081265dd5e516fd32e632785e506f532de3a486c3261132d63fc93309967062c11d4cb1934232c21aec35d0c2d32c68cc84d1232132a6b138478994b1e3c3274c9d890a19aa645c2d126f9322663384a897f319743fc86c117f1320e130812098d30e3c7174c67879238ba3b0c7612799312e7f78fed09ce3fc2622d473080d30de3f894a50d8930d62f2864f06ed303626182a09803589c6834bf98ab2185a5f7c355003d2fa609b801e97bf0154ab94ba188a20d54339801e969747ac9134b2f9ac65382570d627151f061423c4a5f844a08dc090420f986e546c1074a2f8c424f1a4dbc5510a92411a4d8c21700e9255e84e9125054a43724a2c32d1695247615682b920e1245e6898596922b113c3fc85e68347072400f415f807a06740d1867302be034c0f6854691ff17dc2fa822129ad23ce8b8819720a522de7e8913b099e44e2459cae125c122966a78a6c88d705540b19328883b200ca4a42fd869e107423541cd85fa07349e2415f8ce600f40af80d290b72fbc0d947878dce16e43c3406180c2017411d48598a9a35b2423c61923e50a1e30c8286905752cc0c085308fcb188c99a44238ed2108c3ce43d3a1a638bc1e9922488431c0459641c584ae071421082008fa30f24b1b47cda5561a3a001c00318011f2600194208f77000c622476f80062e823aac00318951bce00189448c0f000c3034109800604221a4c00306911b66001876e8d0f000c34342658006099210ac0030429040e00181028b23000c2c846b7800658ea339c0032c2119c600196428c9f000cad3461f8006474a307c0031b9d17ae001966a8bd3000c91145e7800648322f2c0030db104f6001813c8aff000ca11455980064f9a2a3c0032599130e00192de896b000c97344b180064742242c003251111e6001928c88eb000c90c447180064882219c003247d04ce0018132859f000c3e8423b800608ea13ec3a91d7249ac606426b93622e6211cc243081a09f498e411d950e159c5414075ac4e1d3a014c61911fe1bc2008cd250e15000e014811d09b2004411c80031b2e356a001c011023a00a46ba8cb9000601d42f385e50a66384211cc23904d50046008811d0052000c03a84cb1e160b3a008c11d0052132c6b28c350052187c019854708f222a448288a5024a22b436583f3025a361c571844b00210b3e2f385eb1aba3c4a135c11d0052132c2f385eb1aba380211cc927005108d602c82d526f10476014811d124e381a117cb2f0af228ba08ec02908ee000c03a8f0b196900a6014800300ea0474113c03b14bd06ae2888b88823b06ac65a8ee318d200a4219822f031a021408e8ec519521bcc30c87310de219cc2bf411d823a08e4768411d805208bc04c8095031a10cc08e81ab196a3b8c03482350bca089c2f589ef171253c40b38cbd1b7606bc5f487350e621cbc1ec86f318ce31ac24e89c9025a09341998ec51c561194242889d116e216c4158e19059d08be21981ab196a3b8c634802900d21eec2f285e90f9217ac1178cab152a15c465e874f0e96240433483cd07b60ea4324849d19762e244e48c6b1d8a38ac3f28249066a1194242889d1166216c48282cf0c421bc2117ced1086606ac65a8ee318d200a43dd85e50bce08e442c8ec504d63a4c02d8ca90c4a239c37986190e62255c3788cf3122a211c25a822e886710cc76884ff00521eec0d587c90e961274762874f0e4e32d47718c69079a272471584851166241437886211bed10ce01485e50bd610cc24e8ec51da211c404a8dd50ada51e2238ced1047217a42f58a90886706ac65a8ee318d21bcc30786190e621bc448b88770caa1bcc72d82bd1bed04760d58cb51dc631a4014806900061eec2f285e90f9217ac08e86f30e96186439889af0de233546528917012a026443b91df08ea193c06c833717bd04767688029093a3b140d58cb5023a08e6273822f9aca3b2a08ec0290f7617942f487c90bd63274650856f0ada2a3cad588f2805300a408e83a9046a089c0d9800300ea1eec2f285e90f9206ac6aa874f135e3b942194029823a06ac01482bf045e14cc0cc89dd04722fe47714239823a00a415f853313ba000c03a8621298e33440068c83009a542437988590932155c6e0422f8f9204741d487bb03561d3c66341ab80063c2c03a4029823a0ea40018075046a17942f482270f92179c0d981ab1b3600a42ac89af0ce21742014c1ab1b36347c08e83a9046a089c0d9800300ea1eec2f285e90f921d3c70989af1c8e1f3439a8557005237da0d5cd1f000601d40a281ab1e1638842588e12835704741d48235044e06cc117411d835604742618d5508e21adc68f87270e8e1bcc3aa82390c1e232c13780351a32398469b46b7846a17942f4822717de26ba261c4711a3e08d42f285e9044e333468c81ad0a7e00c44db84c30d9632ca261d4ff1a3d11c668f853317f2249c69b44339a3e14cc3708bf91a6e00d4a5188a9120a229409288ad1a02346465986cb07e6))) (q (ReplayFast.packedGroup 6 0x24c4212830905f252ec1aa815506e91d360f88c3681131fc43a6407d80fa02225ecd28f16e207a40c8934d29da07c446c9669261a191c029849b1b312dc621281e88bdf2c341d98aec83d32f642f780cd018e033c5b881f1111603d4183830504fa4d8435381e9126247ac91941e9a12a45ac880911f1b723e044308e2f109207a486b4bd98bde033c5b881f111161ac407a8307060a4d84a7681b90d4e54fc1f7d10121ae447c1f7805322c52bae00a872895b32bac56c4587aa1a0644acb888b158a126c949856509fe161c30d8a9a958b12840298d988bdf17bc08f46a7958a1a9a044c0891b1517be5ec86a30d124c848f492932c624d841818c8703062dc40f8888b011a54fc5b5943906822f5c6d385ef09b625ac7ee4da79fca133c8bd4bd983062dc4a7681f10372222cacb953f032254344f682e90aca369c24d805322410ec61d88a8c96c72d8c5284b7183e2374a575c327082610345ec4ad9864e2b642078aea958b5524209840d16e11a9e56a8ac5158d1a569a7869509961a9a66bc5b70b76335a572cae51256551c12185bb28053816a0f84069c030d5c2014c09848614a253bcab9150e29dc3ae85298fb614a2572c327181124ae5728327159d0e163ae83848d3b1f6c719892a86bb0bec1ae840483e307c434e830526c238047024e078b32165c59a4e058cce12a471782dc83e3380408f41eb83e207ac2ae4e01812e1a724a4cc47129231ba6fbcb350a3a520a6fac0b305fd1a7634e8d0384b60254aea8d0301c5358e6b18f7b21a20aa48464df388222f326f5c7012cd1379e15e82bb1f3d1a7634e949d07d137362d785b1161d085e10b858c95d337348d38ae89bc30a2499043ef861a0fba1c5c38b059d322616982d11911272e3d890811eae0abc8354819a106272c86547b18f62206415d82b91ec9376e3df8c1709692b0eb138c0f0f160b3a4abce53054a37b248ed097054a4362090c957123a2b0a065d50d02420e9c0708351003d031606280cb003d358e6b18f69054a3d7a6ebc58b0ab93756898910723224384853919d2cfa413a6e9c663186d1a763f886630d3a1b12699c48b0ec90e160dd83849a3705640b4801e8597346c16590ab057e3e3a165c2c105963d6268dd16b212a0b0c7c0469d8d3a1a7c69942b38012374c15982a71a35374e0048d2d055237b26e8c01704c91be602886f9000d373e13d829b0d0300242614593859e19c42c98680986330c443540638952018c0d64dcda35a469c7fd4dcb8552432a273c4e7225d37262a795ee9b8f42a47c682c3233d371611480b923d937060e186d89b7f166c2d88acc9b7b09548ec933f040136ae2d78daa9b774bb41bd473f8e7e2e3a6dcd1631f0242541c1916a9b6f114c8f6801f047604fc1d34db59a8608ea6d4c4410941308e0e580b48f071e0c6d48fb697030deca3e835e87632e041d88c229b67122c9494b8f82122e3a6afcd5f16f532ce5d28a510ade2eca2c7c4db099a135c7fb41f18aba07c42c785d48a8f151c6594db19b5a36be2d885ab159136b65d385a7159d09f613e949e9b5716ec567483789ba136478a46b78d6e20da673c5170c2e1c7e38f8ce69b531e0c7dc4da7a2ae45fc26c8fe49b47290c5c685711709366e35193709b333f3489284d922412aae845913b20722aac561d08b219e0a9c892474b8e960dbca5243af804e530a0bfcad315860ebc563406380c605fc24b4d978c3a3aa26cad1ed23d60fa26c8c6a12c3536361de83b71619340e0aa81ac8eeb065468146818d021dd26c5d1eb003e04cc0d74d8988a6185c60b85e52bad361e9758a869b0b1c641e687529b0718dc3924d8184b6353498b4a398c3628e26bfc66705c509be316826e99e71b741bb4c5b8bca0dda603ccf3197a316cac98c069af722dc26c84cb1fa535e60cb81991e8935de60b83a29aeb305c9ce4a75846229d26b9c23124220c926b8c053243a27226b7d45f242d35ae60b83a68c3f187c16c4d6593da146459f4d6385760abc8394d5f948215bc5bb4389871217526adc5e724a1355e040939694c32984afa8c069aab341c8324d53a96e1464aa1461f8c76187a6a6c1632bb51026204801e8e9f1f1c3dc874e9a970454028813c999318e4b2a443388a20b3c2198cc89a931f2c11985649a8f057400f4c0fac4e1d2a5ebcfe322f213548bf4ae98996400a418cc0715d2303c4188bd69a8b589c48042178d3a085caef4d43803233a26a0d32d05412dae3da8b6a8b532cd42d44997966a2b942dd8c0884d7265c1354d3f80c20a6269ec61d2ad934e660b82ce9a6f1154190920700ba3462643c019190d055e07681569a6b0e941b083a69a672e3ca3b4643857a232a14fc455059e0c9460b8643053d3496692895a9a5f1a8c22a87f12c4e0b3a695d1e9094134961d6898a9a473eec4ee8ff896c70eb45b14d1f80a6128268ed59514a13466261829e9a2b099c1f483950475343e84e909909ce426a639cc73192933263b68616990f004c664438b87161c7c30b4c73951a15bc643411d823a0624639856f18ed2eee5dd8c8099cf123c323411d823a15d42b58c80983b30746738c929a1b03fc0004d0b827a14b2683c53d0a7e14e48da4c178e421c7430b4969982e25a2682cd131a03072c2cb4cef8a1633ba678c7e90e7e085437b418b831619ca677c50d2989) (q (ReplayFast.packedGroup 6 0x19c4b3445938d121a3403e84e712521aec350854100a6128436185928a83176437685411063520c66b8b208e1b01f4273870d0076127c04d80591ba606440dc847d04b61524b45475592064492386c33d00fa374c34484e70e1a13141fa87550942014c3c0cd7b116e45142698fd48eab1a2403e8931182e114c36186c10cba11c46c48c872cd21b4404d86dd00720de2386c07d1ba6503404d80390e1a06442508ac5091624c4b3483530eaa575c18193488eab0d4c1ba470d8d421b0c32e849d2cd24a0c11b8670877b0ef44f246ed8f4a40ec89e952d2119139e00a927a89b7007c1aec1c906b90a7e29a829e89871a146118aa68967341c4d443b38966306c1d98c7a88b302bc3aa429f8a76355211fc46b14e905d6376817516e908be8a09115210a2de481b417593260cb45a4407da83a08bc03e81750fe23612117c66302eb01f40ba823f0d120a7a0bac07d045e033406384c323da4fe426d80cf017608fc22c8453283e1a343448305182e35dc9b08401074e0ea461890d313da4a4c254865d125230a42388d130bc61754386817512d61e0489684e722611c362c38b350e1905d664a8c930faa05d2386d14d1f320aec85d469ba3da0e8a2f8cc571869136e11780c7019a08fc03e84530232045c8f6823b0d12305ca468141003d130e183822f845e047a222c597062f15242ec422f845e1a2403e823f053f305cad8422f853e08fc22c807d08a620c4040808d2a1a06443468b6b07460e9c645827b1b36434c6d984c3277e1f4c25084771862060c4bb83a9251e0dfc11789ed088a0c2420282e50be229844b5831711162a5453b84db189517c64bb8a9109fe222c34d8e070be11a6e47488f524d2228434d870d14ae57d45f2488ba262429c15e919a888b060c4bb83a908160c0c212836f06da11843198341088a298418b8845956629da222ca911bee13fc222911c8e1b2b649204461803e52f45c1422f986225dc1d484ad12522a9cb2e8309081627b41178a61062e29dc51985bb15710c5e5dd8461064e2264934831709bf32f4226c571195508be54884ff070a16c4a43856f045d0e1626f88450be105d64bb8a8719022f846498c4318d62c2464a870d02ea11341c24445a2be41748e290bb238604b401882bd088921be2c791bd2012134c8d6458f8b1e2ba2418c23f00fa4d8499086a3052a0bd404683032cd257a4ac2429f823e1a24a86823f00fa0a7c11a8d6a853f1b0c22c86c10d1201f40b2932101ca0a5414f86db0c2d1e061938ae5125606ec5ea474d9f0a0aec84e46258a924bb214bc019053908fe11f807d0d12305c1a88353274a59a498682970cba124c323423f847e4a4c03e8353091659a211fc07d047e0d44071423f80fa1a243a68625180208fa312c689182e114c36086c30bca5434b34863b074908fe03e83532cd218941a787810e9a1a2460b83432a1a060c0f283a50c8a0a5411f458789fe2a4211fc45904f61f4c44589770d1a01f418482e5118e161c62b823f09fe21bc65f8dcd0be223a4934869b10620ef452b486fa3360b1c898458780fa1164346888b06122024463811f10de25ac90e8a910b0e2d6c68748c7a43a27b2437d167212a45ac88f886f1fb91e0608f830326c2102c3a6888b00fa1a2460b868d068611642298081011a54345b583a50f020b3c13d87d3293259741b4843d01c22e0c4bb84ad16e230dc62b823f09fe231c2f89487076e3732463c4ff11d223ac4638919299a2a645f38dcd29ce2f3254cc3b9076e299211fca9918e22c0461d823f14fd2a661dc83b71531315e6c383b7077a324a61bc28513d930d65bd8bb10776292a5b8c977050a27b45b88a6114ce118419388992252449c9348731062e32f260ed09d13ba45c25b8ca9109fe42745add12512af0af48c04903a246133c7e6474d80fa0f343a64695a69e1a546bd474d80fa114c3a686c10d86179432e966890370a04394474d80fa0e3c1c88689182e11643a684e12cd24c3418486471012123c08f8053093627b46bd934e8e9b01f41c8838f0d12305c69a445980fa0f2422c46b19206245a22cc07d0d12116406680c714d659a460b82912761116603e8459052259a4a8694e888b3378408f95690d1208d4a868409982e0e920f8c549122d01f603e866700fa07c449c43ef90363072156cb9916b62dd20f4cca90dee540203ec68d00fa0ab4182936080fb07a4360807c86bb0d74203425b93da53e459f418f831e185a03ec957055a033406381f111160c1c03e893104b6038c8f5801b02aa36041ba81172a3a04fe09f823a80fb07c40f482ad00fa0c1c18292cf019a031c06786c30cba59a422c888b0d6203d41f7808108121a9a35cc6b913d901f61568957019a031c0f8888b00fa24c407191eb02aa4c6203ec1f103d20ab49678689019a031c4e58119022e1274949953d2526272c24f874d123a048420e807d1852132c68790db054a448a22ccce318690ab622c811e854f002415382ad1bc9255e33181e8923b255c004465b8cb61b0c344962718ad11660f48a5f2a1a127c36186c10d1227240f8888b2b2e1974331849d2a7e4a4c22c83f524aa11c440189ec88b31d3435b8e4708b11d3648e912083d32dc40f4874d186e0c145b58e04986f0c1c1828b6b0806101c09f8bd981024e923a6c11f03d22f640f8888b0e9a) (ReplayFast.packedGroup 6 0xf1c273892907f610c4573872906ca0d8c0e286bb16c61d64211422f8e2658920c7c6f906da00e410b818f181608bc02984a11a261d2432f83090cf61a3c92e879d0a9a4f0c42c46f9842e063c1178053186a302c1bd86df0df130d610b818f045e014c58486f9894223ec30786790df12c7692a82ce845f063c117836306da0f34573c3090f02202405b887507f62c72117c217031e302c573822f06f6020404683cd190e0c22117c21718161c9c60f8361045e249c80a907f27d642425f8cbbb06064b8c1904ae789ce063c1e68781125235f41fd8ae706da0d8c58ec21b0e512b9e1e694ed0f0219e43938ae70606370c10d941306ca23ec60f8281163a44fa573c30906de0d8460f8281045d0fee1fd946c95b71a2c60b8d2a95832b9c56d833515811fc65e9854329ee1fc427f8bf08a83164c7e284d321d9063e0c78053042e30d42a04d2b830a0d2261ac3e9243a114c2508b7d96860cec335868f279a18dc31d834911c604c4aa04b37919e1e3c3c589471a71150610b818f02f2014c1f4921d08a6128419d8b430cd61a3c9e686370c760d246b98a87074e0d9456c855d12a50a064938fb309b2422a0c7c18f07d215041408b370a820c24040808d16fa1e042508809016e122400f815d135d0a0618482170cd618ec14080b70f012df610b821386121e042508809016e122c10988cf0dfe15ea2a0c21706de0db421f843d0c022cdc3c08dd70a8110ee3ee843a831f139c10b818f16fa1e046be8419119d2df610b836f06da10fc58486011602139c3c084a112521aec244852c831f0fa45be818e8427380c1bd944b0425063e184867b09ce1e044948d7d03a21ca4a36849d031d2df6273836f06da10fc21e8b638a821aec3c043b196c60ec25b8c2f716e1176e38c94988afb15f45268c3516f915f62ed857c956b4d9447182f7139253a447d4aad907653dc1db854291a3234404d49c5938a492455a49c58ad62ab2321c62b0c851d164e2874496f340e48459151223614fc5bc4d138e2e01e4a4a950d09cd341e4e48d2a899313246e14b0b90ea086c6e14ae795ce2c2a5b9d50d29ae4a525acc7b70195132610d84c89687184c33543ad865e2d0c1d68a3a9487290c5ac83ad16e5103e51f840f14a12d9e5b38b75081e2e6a67dc705119d2c9e593958c99af05e495f8cb6997f42a415e919e996f139c580958502f132560c2959c95871fa45614c93a26e14dc8994b05960a1a3a643c14323ea320617c801e98171c141b788ce964f14ec29b913c963b42144e290cc95ef2bdc593840f1605271631682ab04de232c0168fa68e8b408c86a873f96f2431a284c7450e7d14162828a90866f0cdc28449bf937e449c3989128866f27141958337136527166058329143514264e28bb4835754dc58e95370a1206aa25ac4310fde12d42764c6b9c6a13ea62bd2bf0649312e7e8802b206d310e3b48728896b1fbc2188b01089e4c1ca768cfb096a4ff4132878b06f530ee2188308986f2ea49b281850d1d30d61dd8bb498530594a1c4bd5803e2f361a883a695cf2b041938ae695b72b041958ada85034a3ca8684e105021ca45ded2bf11c50a061a784050f7e0a025ddc61128b52e0ea77805929da03941914b71852a185a5adcc1727612cde131808126a61edc6fd80e5011a128486980ca96131854a2d4b01802e4b92574cc171c060dec1a783530e52185c355864695cb434c3228a1c95b314cc97643a18bca0e82543d307150d2ae655c84d31f792b168a0914b09a63f6a55cd1a9124e42da554c43107d12a661a78402950f139c01c809b27620d8ca4646578592195a53bc0e1170501c615d807094eb1edc6ed4a5785aa35c23b0c6c10ec11f3633b87cc93a716945de49a58e46269248ec61515511db63b68e00854f0a9c48e49a98cf21822495c2d3196d073607481cc88471fbc21149038122021c00f468184f61a02480c5e12891231e20989d28d7719e435d4473889611ca038c02700e11fc619a8b368eb71d6c90e4675828259d2307c6750c1d164e87290e3099e3f0a10bc07d0b2600dc04d805b118e1fc433187910d8a184c10b48b783f222da463c07d0b2600dc04d805900b6015c27380d32af61a2446383e9182e1384b34865d1115231e03e84e70b2600dc04d805900b6034c46381910b1a06e4a3d825a918f1a2403e84e70b2600dc04d940d00b2016c06986c3083a4ddc03e8c2913da25a42818120916f07bc3dd488bacd24c34323481b86fa0ddc0f981ed2a3a1eea2c9c6890b26198c3c896270df6240234ac5d90d2a21bca418dab1765161e59a85872299164e344807d09ce164c22787f910360c249f1821f11161b0432e8bf92cd21ca432784ed260e380c4e4488ba7c6087c3fc93bf03ca1a8c46c9634903710c42c9470d93da25a49a7844d8a061434a3c844d1529164e386868907d2305c2c9888b103600ec03e84a100a61a24273818f2b6636443c0481b87d201f4273809b1b2a015402c92171035063e27384a100a6016c3c0809b125200e4244848b031e26ba445c68900fa305c22984e70d861b0432e84712cd210cc36e8cb90e524c1c6b745938d121c341f48c170606164c2fe8221044634d49a58d9b046a56ca2c9c07d0e1a0fa43448c1706c2523404d803b06de0db421e842508a6164c3c0805309421bb636186c10cba)))) (q (q (ReplayFast.packedGroup 6 0xdc0f681f30f91255e1268aa291f309646b048d1811a00dc46848d58e120df23d6c7f30f590cd619a8bea87fb1ca41fe83089157476c45588d509a23f82431c9c518091d565c194628383114c8f68e17047607042ea474ba1062774895471589ce1c5426247458e9e573238ac05328da05e2389d61b163900be6258033005e3e9a386c53313b91c0e8df84d320191afe7fc84d52349125624a850d0a16266a163c2c7057242f235dc61d10c51ade89d908b22a254b481c43f7861a0fda2f5c5eb1a311a9638187508ca71c4c95f8ac28c1351fc34744af92ae4272230c4f709ea51b4111823103c10eb6229871902110e3e1f481bc845f1afc35b42138f8e1ee43a541e989ee08bc27d40bf90762beca6288f92d5502864b4850f2a850236046849b093e163405f80a1087e1c24065c55106f9028610b81e9019602fc04694a70936325446d8081093e16346ef803b2a2e1a3c33d8ba901c20c2423081b90142057428c89311b465504a838d0f026214042209105208a45e486e967d230507a6046849b042e032c64a88db251e020424f858d017e377c01d94a7042606e41c7868b087e1c243418dbd137e150c6738bb503d244921c7d4a72a2e1a3c3aa867b126202841844213819602fca53808d0936085c64a88db2a1a4a3c040849f0b1a377c01d818301c21a3ca2d8a750e121a0c1848565137e0eb43aa9543155a07a2070c61117524df2065c0bf042e038445880ca81c3085c046803b09ce038404d80590936127c2c680bf1bbe32dc0bc8cd72b3a4f5ca2596512c2e1c32070c0bf0d76085c046849b093e163405f8ddf0076026c02c805509ce038427b84fb042608bea8b96191af903860dc858d12521d54498857d250e2d6c464838f0d16453ca3d87390ca502fe046849b093e163423b8217017e0f6c38394770c120204947950d29aa236c03c874511c61c540708bd30fe2060c11796390d4a563c5609517242616c40f8856f070a2e142578b9c81c31c1ca3b87150e4e14cc117951701c123e627f8f508e8b0f34a76862f17522c12304c08d017e126c24f858d0e0e51dc1ed87270a6600ec10b84e7013632dc02c80550e2a13ec494822f01c31a3c33d830906c20db45bc88f30e8a3ecc2679088817f085c47c80bf28fe032e347867b187502fe046849b11f2085c64a8081017e00ec1f4921d0196238caa0826316b24d4a065c217017e23e4046849b07d2487464a8081093e163401d80e11bf6032ca1c95408197057428f854f1c062eec5968c8a817f023424d849f042e23e464a88db017e0f1ca40947f250253b4a8b843116e60e3a05fc08d093623e410b8c9511b6020424f803b07d2487405f80cb1bf60e3c33c88090c11032e11189a901961edc9a9838f93da550c537934e817f023424d83e9243a23e410b8c9511b6020424f858d017e00ec317838f030603846fd8a57003a50e4645861117761a3c1848d2b016e27b4aa18a6f14ef3f548a284d5229929be47985050a02193465e4a5786fe007c0ae854f0a92354c28e8e03223a102c21f8cf72c462aca070c58d0076038407294bd191605743088bbb0a9e2ba247cc08d0936127c2c6803b042e139c04d805700b2015447c9281086230ec33d868f14ae1f1cb0c94951afa2f7c3864a578b1a13ec673870c91f30fa42708c6b07d2487438686830d1e19ec1848d350f6e15242fa48f39fb2133c8a448d5a3b63f7a2e5c5cb2c5521663d593bc907f0fa45549294882b1fa43ce418f882a0cda046c08d031e1aee45884310d751be6a5b8a6f066a2cfa34acd4907150a062298d388423466480481d920b907a64bb85f1152227b434b923d0b62363451b408d842207a410b80530102023494782810cf20eb4304d45b06110eb640488db28da1f045534281842254340f4821700a6063c3c183f505720a04a6a86090cbe01e464a8d5f156a4df446a83ad2a311826a6a8183010202340c782171bbe182467d8a228c13060c5dd843f01424b8c34a4281831e0fd410b81e90422297c029953f094248745be40a197760c0c2308a770142526447c829c83d3084410b818f0f0219e4304808d258e0a0437c865f0d1e32540f446f99bbe545c21f870514450a061088217031e1e0433c8609258e37ec6cc950d011a54fc2be85f129d2142c7ea913b0a8a0a048a685330bb2549421f8a2285df0bbc49391750e6245da35dc217119d084e33c945a8423139c0c782170426014c0bc946d12521e0c1fa8211061219ec35d86f90e0a1d663f480748df3085c34746bb861219ec10b817908aa24c435d8b3706f91aee01c8a870f8e32da108c18f09ce014c10b817928da24a41fa82b90b462eec5848303087e109421e821109424f3466b8b2d243e2fc401c82230462295c22f80c315b206ac49388f28423168c1238a7b0afa1f741dd8211131e2d9441f8ac68427139c0c782170f02366433c8d7d04261aec39481d1282624c447d95172c4e2f7235dc7810cf2085ca2d46538afa2ee456984b5933a35445bf421389ce1e04494821728da194c1fd9349093a4c1c1818212838b194c585418f838a014c0c783db042e12d4a3f8601094112d60e28053031e0f1c1ed84b50941105620a9566896b30ec21884e7089e085c33586012b9a18dc3f784b518860b3a0e2c18f0f0219e40e28609190507160c792810f02) (q (ReplayFast.packedGroup 6 0x1702030c01903a6018245bc1d911791bd686984a28ddf04ccadf46038dea180c377486fac0e497c718486982da351a41fce3514210a16142829921a60a6c0c39654907b38d427a4835ab3a09923facbb10a222672326c6a7156e1fd4326810290372c8463b840d189d119656b84652a5633e2081c103188e104464d47c9919a1f22259c0c114550a7e14f84b28e871d0c57b8c7d082230f23fac6a7156e193437247c9a57e1c2c34580a08eab143cb55474395ee104c2068c548d7f27dc4b3857113fd1716212956e8b1f163c28684ff13b1163e2e289e0889b11344b440818b1e21bc04086be8e2b140441a4587827a42c2282cff9236231fc85744e782121a3a1c7ca491641085e2bb8a4683ef1cc413741e98d321a5c56e41d593ee27ec2b7896683831a2c56141bd93262e6c5ba8c15172904fe6658aa10ae2336209ed1b72352442c44890568277461c8c484cf1fd5040e3728b0c817f0d4c5e340a18f1e1e2c140409b8d5a5932046c68f0ffa0422040c4dd2001015e541856d15150156046813f01420154040811480ab015402b87cb093a08cc2b282370f9e13ec11287bd242a115422782170135028602a8057011a02ec24f8050813705e402cc0bf1ccd015e046805700b2046408b813317b1015e046805500b2046408b8bd900ae127c04d874714c5026e0468bd9022e04640408055027e085c24f8037067619ac98486371b6e18241f48a6280b3016402a80570e7a1d0c32f8b8e80b3015c046813f00aa00dc24e8217067610745a1809b00b2015410b833b2a6101663858d6126c626ba02bc08d006e015c08c809b037a0164046803700ae046404d8b0100aa1274050822100f2085c24f813d0a5a14ac36d86151ac2046412b81f90e2a4dd202cc055093e023435b80370142015c08c849d044201e404d813d183e085c6b0811903aa2abc0fc81f71036218c3a4850f0a16318202bc08d00b22a1c04680370136271402a849d0142023401b809b00ae01e43e48b01020635840e3852a8207015404680370136127c08140a1811a00dc0508119013604ec0dec1f31ac104ee04680a102322c0402a8217168604ec29681bd011a00dc08c809b00aa085c09f849d292a1f1c65b82571ac106f604680370232026c02a8217093e06f447c89ae837b307c11182210f461adc47c88b514a621a2050c08d027e00dc02c80a102662f644e2801e8143023402c8055042e2d0c09f849d006e04ec05092150f6e525468540a1811a0164543808d006e2c0409d8055042e2d0c24e80a1135d04fe06384e68277023401b813b0232026c4e2808d006e046404d8055093e04f62ae81f91ac104ee046803700b204f45ec809b0f9204ec0f68d608277023401b8055093e016409e8bd90136040e2ae88b71ac1028690e81bd071e2aa4236837b0f6e1ed41af91652929016611581170f75015602c849b0142015404681170232020409f94f314e903860048da51ce609bc6f2405980aa020404680c7022e046405d8d4b2749015604680370136015405087f52396358202ac08d006e026c02d80a109420154273803701a647e4a7989a880ab085c04680370136016c050805700f2015427380590e4e034c557813f28ee32dc27d80bf229e433c845826f20710166046803700b2026c08c811729de4e9409d81330142038408188d117050386046803700b2026c08c811729de4e9409d8133014203845c191e906020dec09fc7070b1903861e680a1811a028408c80e12922070409f80e125020234050811700fa126c01b81e9018e20fc3db87b9292a13ec4f6934f2a8620ec26fc5050a02137a0f4c3c701c10706070844f011a028408b8119010200dc06393a502760704233925306021edc34d8b828383028407083c7290253b2070c08d0142045c08c8081027e126c01b81c101c24e940f4858712621d5403e84550f7a1f3c753935309f61fc23aac08d0232045c099813b1a21161e229813b28ad07a603e80c707d248746db87b70f8e4d4c471954081c30284046811702320204a7793a5026603840f4875529d907a60468119022e53bc9d2813b0266031c01b869b0f8e1c849be88d126c9070604680a1022e04640408aa3011a028408b8119010204fc24d803701c2031c06783e9243a114c03e91cd060e07a46ca8db7003e08ec27087b70e42385c0e493532c4a07046b2883d0b0e25aa1cad14f129a2de2070c08d027e028401b8081022e0fa42298119072a08ec339801f026a01f48e6830701c254c470140a1811a00dc04d8d61027e2a4410b9281011a00dc04d805909ce126c8e587b7292a0282548c08d006e026c02a80591522085c0bc8305063d2a4604680370136358409f8a91042e295c04680370136016424d88b71e362a9c498912528ca01ec4df4aa7a43a0282548c08d006e026c6b0813f07d2085c04680370136016424d921d08a622dc78d80a193da02849a7413f9a3e04fa531c0bb060e014409d83748eab023408b8119006e11543aa80ab003e04ec468c30106e90cd6909833514c60c9c544413f91a22a44a5388d1152251fc0468081078e4a0441f87b5274a033c03e95170682262209dc13b027d2a4604688d1022e04640408a911547295c53a4a9187d2114c04688d10232045c543c08114eb04f49d24a6f8e3e497252bc4531262394a4e2cd611353) (ReplayFast.packedGroup 6 0x334e87c89dd20ed332e0b48dc094df29bc1c54cbda29a402407f8f9894bb15b42bc8a5c996f04445a84caf90f227b2653c79525e53286848908f1eaa02f48434ab995a603044ce4aaf88d64e0a550c927155e1cc455c49679722414c69181951a190626550896706720622646ccff19360ce450f4c7b8aee25ca4ffc9ff18f60ce466c4c8b83fa05ac5938b66903f207c8c74a838dc62a0a641c4cb214931fe89591370a761d2a103c207259237d263ed017032a3d6263bd5b52429319e88687312215318e44088c309c5318618c95fb130e08e44eb4c55a89e2da2627c0a107d120ae3099277105530ae182811e98370b741c784a6972f21a465c4b75923a21a45e349bd983626f419c8c2a96932d245ba8b972546264a625c31d071d310e371850927e930d606480d1003d302e1a8962509264e92602cd951ad60fa22d0c78b0f1e1bfc4e644b184f60024258438f98ce434a106c20d0b420e3a077c4f709ea03bc646475599de1d5255ec8df2c660202422c97710892a6e7d989dd1fa101be060806e902f173c40b45458a8a4d6c8a645458a8a3f4426b8fd4840308ac1118200951b09ec0044973953625cc546882515792fee18f813926512fd65cd8b95172e264c5ba939f15912fc67cd908b229e0b0c7bc4beba652481a5efd08d22a60b0c7bd4929816224a20abc31f044608c4074815697b31c3c22441e98d2e1a64aa581e908262fd25e1caaf21652e76855892723192e467ae89271f2513f6869829925a2017427e4b8f82924caa5c2c16b17012e0e82989dd20351d563aa89ef0a025312548ca91074d2e065168b8096fb03ac68b4b7789de35725b9d1ad13ba42ea46fc7b911bd10ee21d8ace969b36fc6d6443b93322ebc5a6843b176113963db84e496cb08640d64ad79d2229524e6c6812c49207e40f8ff490371f0c255450593b627f40a889e88553166440d85bf1aba1e0c3ff892729fe04ec28282a915ae25fa40dc977103617bc91e894318f125fe4ed897f081a27325b1c4510e862d6e00389dd1bdd2d663c189dd02752b6e2298ada966f02e48f747038e06232426c84cb23263fba13cc6212a4209e2590c8a506f52abe5578fbe907320e48734b1d82023aa2574c5e70cd52b9e5738ae8962349743ce4b0ba31227748534b0396462c0c4bf882516212c1632886210c3a46da500cc7d19b6329c4128a009603429c493918895e71d0c4188af294df1f045374afb96ea2e5c5648d5113252bde63e8cdb02a2329a579cdc7215227748c54aed8b6e16d456a464d95da2b9c32685350a6e46da576cae90c9a472429d91b2871f08341c74ae78a6a14dc8c7422f84f647a400485650f6e08ba536cd4f14da2b9a574d1a10a76462a573c40308021b6caa945a18b4216dc599481b98ee206c669815119412b760098dd8855342cc7ca82a921d1043e060810e8b0703042c14ad78a1e2e5a563cd4f0bad2b0e34594dd01411bf637e878b0ede589255ac3e100a92abe26990b88c1f183c3474aad8f7e1f1c3e5838a816b19e405a4a9987960152452c8a523e91caea32872b0a1e1434669856919c923465368bc30a5d22d66be85d3010117be38a88b487732754206898487671dc454c41ef83f207bc30343ab91a22fea0bfc3ab02fd0ab61d982ac85c30b8425543ab8bde0ee41d58af294931ef436245598ab229244424aa799aa04140838f3893973f3c89881011ee9251660b938085c30b8436186c10cba59a44e2867091c71a9c8cc48d181a203248f592da910b1564468465b9d224ef2170c2e109550e868c18fe909b245da089c0d702250b86333865b110a0b8423786c10fee197449884530d1259a460b83a0910b198c471810d05c21b043fb807d0bfa1a241108225140a3664442831a91c70b844e5865d08de1b043fb807d0bfa0c1c9bb868d0d120c1410f8221044a31143539237140a251488f43bd877a238a551cd25131d2a4611891cf1b892a2e6798a46950f113c52b43f187e22672504c5212cd122164428a8709b22822543cf37055e3f020e2c0b70389253e0fe939a876b253c5768a29076a2c3250ac2311b890cf6058823a85c3374c50a8a8705c2318c19e4a878cce1ec419e4a158956199c03e84a3139627b459f84890a662852203d16517de100a033d16508060d54203801f045208ac0334a839ac20a7219ec9ed250e0cf44984a7d931e228c4cc4a7581a203249d84a4584ce28e633980d2942f28e44ad4945863628e41938571128a2dda502ccc90ce2185a4b8cb91148a15c45cc43bd92e20edc1de497192c60ee44b8431b86362672395d1df0e5628142b48a1694c7041c7134a538d4630a217dc2fb28dd292617d8616948f0ddc6ce837c947329041968a3a89630564258432796fe0cb45a842c58b1e0c9cac342b985720b147ae4a1582663072504cf85055e4372442d1211f060abc86c472b8ae6159c5044133ac1e1cac4cc40f381e604ca372c96b0c3615e4081461b8c3628e4546840d14f9040e3728102878b0f14442827493ef26744c9857712b522365698b7f111a2ed24f0cc17052a4e024e2c225046606ca4d4c223268925368458f79057e44923d8ca1513961ec4a87410da576043489248f9881224c2471c95b133a0eec4c748d1a7b2185a466cd79257122f68648f7321024ae465791268b83369c8bf41d38c76))) (q (ReplayFast.packedGroup 6 0x3424330925d0fda0f7437f879d17ee16fcadf88d08773140c65142398a1e2c8c628840d18f1036607195eb023e0f7406c41eb90064f0209dc2230bf5036607187ed09f212ac21f830901c61984b1286ff24ba1fb43ce85bf10ea16645fb83c90cd20a8c34583a9242a128c10f88d904720e2c2448525082e23440a2878103d6036440f853b027508e66b68dba83d72d644de897f164a1c3c0f58c3d18f231d42248c6483d70ce4591840d18a103661dc823903d601fc6238b0d184231bc4a482470376178c06c884111c907ae2bb8a7f150a07ac5398bd914d108e622d833903d615dc62f823916790ee61dc89630aee27921dcc3b90aee2564206896083d72af451a40e38956038c55780e30dc612ac0f58bc307c219aa0f5c0e303d6298406780bb09562f0c307882d00a204e43864bc381c612ac33487fd14c21a3c1e48ce3021229542b084a294c3310c25580e3155e2f0c0f58307060a12ac071868f0cee51d4ace80bb14c21d1c3a483df079a121469b8007105a0144051817903fa322c64989dc94c312ac07181eb17861a3c06880c90176180416983c907da1ff42518c9d0a6605ac0288a60993b4fd44d784910912007c3aa81592d121ada5e1cbc31887038c25583dd07c218025e1c0e309562f0c557c44f155d2f0e0f580e309561a3cace8d090cee2f0c242882d0e192f0e0f58d0901c612ac30082a30e1a1a3c18382d307da0f243fe8305178614cc2518a6194c25a244bc4bc39a121c34adf8c4316411c3605d800700a2028c38695be94cb169c67a4a6194aa12243aa4a5d94c22f0c52e8a6497872984afa966c83d707ac22780e309562abe1eb860e93972a9c4e542af855e0a947ae4a559df2360c27341e183c21e8e29d8e748ba7420c7ba8dcb18fd07ae25581eb01c6174c933860e8ba712ac2e9874703d6038c3d1836d14aa307c0f0860e94ab12ac0bc886388aa183a3d1c1eb01c612ac307868f2a2e1154116823708a219ec05c87288ba707ac0718601095514ae557832483d714ac1b7811f095619a4071852b09560b4c1ee843d06da0f24347951707da174c34786772a2e3be43fe853303d6360c084954103c1174e2ec85d31a5114ae07188ce89df13bc3574487a40608ac075855905fd038e07187ef089e12ac29587a3090d077e0ee81df1f591e8e3c58d5a890f12ac07187a30fde10e42438b108f4714ac07187ef089e12ac3c685e707b619aa0dac1b51eb51c0e7b68bc28a570f5c071418b9b8602dc26d411d819e047a071c11d03160c1c07184ab0f861d1c104d5af0829047608e80e3041212aa25fc621245d08260c287930f1a338c2f38c9c83ab04e42ae40e383aa12ac330818b2c4a0b4c08e830528c6031c33482090a36145c6be851f01c655044c442098946589406680c70412594424b801b01c626ba104d5d52ab2039c3d189ae83f3001c4ee80a283ab12ac3309625023a338c3c981850ce1062e08f811d8d1612ac0c58443023a1da4a3a95c3060a07540fc835711f507e6ae184510cd6573431b834906c608220eac11d031612ac33084272c490476381818b08861a2c25583a90f861d1c3a095af0cbe23ec20a85cf0a5602ec18280c901a207e40fe965100a24e1c1a4869119e605e460f8863023a075428784bf14a914ae0c5844309561c0c3e195af0e8e10543a493230d1623ec1848e3f0a56296e0bc87808a57062c22183091c7e173c17a852b0f02010c1bd89532ca22b62381c18b14b612ac33096250cd203440648cf924561c0a67cc6ff06b22c4a679c4a32ca2287252dc4ab03161984b12866905a6110c18486d914b60f74674d6890f01296e22183090db20bd4a0483c90dfe1ecc295c15902d205ac915852a8e07110c1ee86ff0e0624741bd470382d626ba07ccbfd01f2314a0c5c18b0e0612ac52d868b11f62dd4216876908a2121432f830905e6128c0bc8bc78d5e13bc3c04b758ed210b41828e0094b7206c381c3df0956062c21686612c4a1c0c255818b085a1984b12830905e6296c5ba44f389e608ea5bad41310ea1e0252dcc5317fa0f74ac14703860a1db20f0c007105a27746f2418b831612ac0f083cd0f85121e31c84a283c310fc0c5868b095607841828d090f861d1c1f095af11f61054243843f178d121eadf8b2083c310fc0c5868b0eee12ac18487c30e4e1d1c1f095af11f6128c13384870d8e1b642a084950eaa20b41fd8489091a12143948ce903c115063c08179289615043c182a50ffe09e438191b0890f0ea49678487063a121236cca5b1b85062e21f818a8ba72ff462985731ed5062e1e4818a80e33e64804914d21e242ec0258070831712ac330962507ba1bfc13385d31a12358436c8cf316221ef45ba8517031533ce25586612c4a174c36c8bc78a9a24745e34abda4ca2a2236ccd0907ba56fc67c45d387ba099c25586612c4a1bfc169868b0612174c55e8b1111be1ecc3de851702ba05b436c4abd8ba612ac3309625123a58942a68bc68db351343948df5003202bc36c45d389561984b1285d319f212ac33096250dfe0f7416988d30e52512c55e45d389561984b1285d319e633e68fa8bc699e70f7433082d315ba234c394944b2c2a128a677c57116553396994831e99b70a2c00f4cd986ae1ca22d9cbb9176216cc56940b381660c2266bc8090611335683489272199) (q (ReplayFast.packedGroup 6 0x91c0b9819b105e243429981d7173a2c0439883f7231d075e2398ab703d21f7435a8731031742fc4ee91b0813702441f58902805f026c045805507ae0f2416882a303160c0c19081d70a66078401786b683c314cc0c98c530ae259cc24485151aba2a843c1859318ce2c14139830d1092161c42e873104da46aa0ebca9d0d6e307c017c02f153633543d284d9227e421439889ba8317024402d8309027f321c1bd40eb85f20d54481409b8116013c02a82d107ae02441b6809b06120d8c1e48ef9038a1e04040819318a603ac0fa8b85152d03ae184819318a615c4b39848909923044040409b8272513204bc4c30ed2370a027c4a10116013c55a83df009f013c045868b012a026c3f693630d0610642fa921526aa1e543c682210446089402a876f05a202442a08b770f020c140698239077e105c35b8c1f0d7e143c09f4095812e025402a409b809e026c183879b0a89026e34580eb10f618f43e7808b009e016c0c58055034206a4047809b2c26034cb2881c309e6201204dc08b0d1603ac027818b00aa023c184887b0c7a1f3c3e0805b08b2026c26d963483171a2c43d863d0f721a44045805b07520b440488099031602ec1828239082e13bc4c495f712d226bc52e95430b9e24cc2878ad714cd062e31e830901362f1a075c04f087e03ac7398e6728ca1d54398848b1cea1bfcb1240eb8116013c02d81e103ae01540d381a10352023c07583050ce60c8406981c3040a181c3ca85cf09121cac35b40eb8116075c02a808f009e078402d868b01d6062c2a241d781161a2c02781e100b602440eb835d031654f44c441e185a22a64683404f8116014c16882a90fda014c02d868b01224d8c90a85f50442088c112854103c2013a2a0c79b00b61a2c0c580eb0b22480a274c78f0df90aa621f808b00a6025c04c809105a21a2c1548305009e0c84274844f2d11013e31e8239009d13a6182808b00a6025c04c82d10d160c842748a6f0fde5a22274d5410fde57da1aec08b012e024424596912c4a240c67c80d28553022c029809701320244168805b0d160c240f080eb03ae2024227845519d10786027887b01370bd4b28809a83af0c2434580eb101202040c5c78d0f260e2c3b7880481d70c24245944b24ba062c90180eb16fa0d7439441d583aa14c2071c38f05b9037e0df89b481b333945fd8bbe8117022c08e808b087a12ac06c868f0cf619dcace80e301be1fcc3a38669090a0eb469b81e081bf022c25580d90d1e19dc33d947501c6545c0eb8ef90c02037ca3d93f481bf0f2406f816b0f65037e9748b208117037c9d380df01c6098c06c84ab26a6535434786e32a2e56743de892b0c02022ca0f95d5026228440918d57094619ec9ec94bd092e1a1c56f91f506f609e62a5952e81bf037c1b7827901c64a9c25580d901be1d1c30082a306ca1b8432483a90d1e4fd433d920f0a6657441e48371094613a43a5861b0552277449144e998a6064c4e1870f09d215044ee8c7c8a8341340ca8f8889d3314c578848908e62adc3ee81e9124909e625580d901be1d1c30082d307da1a3a06fc0d90956037c33482790c1e0786227800702f2078213cc4ab0cd2036443141b588a220b435340df81c606d418383050956036430082d30d1e545c1f680df04f2157422dc3c9164109e69538989273602a49ec8d0904f214cc15186490752314c25e83c913861c3c22d8cb108e72adc28785010d59116e5858b73156e07a43ee86b51216248439d877d037e275c4c3840d13cd037e25580e301b218040da8305060e1a3ca8b82d307da116c2cc86771a12567477c92a705460f741e4837b0686309c1af85d728de14cc0db822b2406037c61686b719aa150407ec9dd1795037e62981931386091ca6d8881112e174c049847301fa1ab427480df0b0a26b2356c9a713e20cbc4ec45d3972206545c14541a10a3ddc9428cd088b734242a6827887ef2774641433f8a1e318213cc03d07ba05ba0dac4ab01b218041eb81b48473339419f8a1c836b06d425580e301b21804169868f2a2e0fb413c836d0aba597c11c42798956038c06c860105a61a3c1f6866d2a2e06d418182a304f217cc1b6804316ca08e43c085330086128c57885190922007c04e878313ba164c3c189dd1f4a09c4424885d08b621b426783f700963e4222dcfa50f0609c4428881513ba259a11cc45b0472307a1fbc4cf07ee442213cc4ab01c6036413c445b9ed61e02154d2851eed09e634786010946485411281090ac20f2452a4239832615dc62941b5919e0366071936301c61fb49a984ab01c61a2caf580d9036a1d1c3d78ca7189d06d60da8d611a120c1c18284ab01c60364af587ed0d16116c47d95af16ea2fdc13c817926f2174c1548c1f12fe08e435b42a987c256fa13cc27927fe0c7a13cc3cd267506d621f84ab01c6036422d95af0e8e57ac18484150b7e21d452d84ab08b61d0407187ed01b256bc1d495eb0e8e2fdc18482e50e2a0b3c34884150b7e21d434588fb0d8e1c9c3bb86ad05e60c749aa854104f21ddc38181b512a60aa2381c703158909e6464878123262a9c4cd41b584f214ec3ff81b484f309e429d81b48e2b1154003882d02f21e8c5a4445b895603643e144498fda115462b83490275036607187ed26a612ac33080d9060e589422480e287731c541dc89fc8893) (ReplayFast.packedGroup 6 0x99c0758097040a0bfc6fa846106b2145c05787552a82399c2a3409f8b4a2c1a03fc3c905a201bc71784a880df01bc14482dd07da066c60b8181179901be19f807f07da1a3ca2d806e8057027c01580311f75027e80d802d1f5901fe017830b00420cfc146807f013e0c14183803f269254f405e80e98eaa43ec81c9151211622448a2409f80fe0a2c14682d10546008419f814f005e0c245848b2d01d2516c33693d7269258cc7d2830b0a6611ec00f81272c9e28740978189013e217442482711245027e176826d013e3f4a0c4cfa509e63282097cf6f205241dc0ca812e829f0cfc14683030cf657fa03fc28b051a0b4401782a30042062403f8307007e02f605e959d1e5651ec06940bd8fda49745fb407f80420cfc0178247060610fc584945b27ae545c596866d06c23e94299847b2872049c2a4964f143a132403f80bd09b6219442f885d105221dc42482710a0a06540a781db1e611416810901f20321cc430c880689b70c2c176826d013e40148038fab19da3cf205ecfa5017a404c0ca8f52817b09c44288829017a06540a781db1e6502f68159031205e1cc4321407f9f4a0c2c03f84db09e602f40a6882310ba3d8c1368630817b40847a0901f017a4062279c271165e212442e82ed04da027c7d544db825e404c83e907b19da3d4a097c271165e2144815812f1e8513267d2830b098609c4424884f10ba2414264911321fe40b448d911089930bb4136809f2005130e80e8f5f218233b4861424788aa0c2433d82f5063a1a3c30b87ed172d077e0ef897c83130a2c146802f08aa008419f847b048e130cace868f1df20622261c37b08371a2cadb424788aa10fc584945b27ae06263fe943902121464392402180420f2c010802f08fa00ec00b91cd067e0624a8b868f1df219dc33d8309087a4ad4297852d088a097ca654189804200bc23e8017002a473419f843f06f606240eb9625263e14b20c4c43f00df31543d94021831200bc23e80170026473419f83e908361a3c3718ef90cf60c241b08021053a21ac2964021831200bc8e6833f08361a3c33d830906c210f420583e90b8a0ea4347867b26920dfc23e803b00424734261824715ee2c0c57d8505018201bc7e58fa723fa3f6a261c68f0cf64d240a3895288370fa42e2847d002e00548e6843f017e380c3949625257e1c7c2964189831200bc23e803b05ba004c8e6833f07921fac21e83090cf61a3c3c68793083506261ee818888b746f485d910f238a224482e435d9ef604047eb4189805e11f401d82dd04f6008400991cd067e0ea41e4845b0d1e1b8c33d82a106124d24205842506c206241238af71606130c2dd835c89870ee45bc424790e2091a0c4c68f0cf64d2423b8147031226f45008b0313fe0ee42dd8a252926276c0608c62828f130c26485b9028d0d761ae87d50a0a09040608fcb1f4e3f6ca1e8774848f13240a884db09de1d746048c970b0627920a8c9730aee331464d815119fd051e26184c909b601fc123814709de1d744aa8c090fae325a277cc4d188e317c41289d489b715dc3738787172624dc4b1962914e5132623985771452256451588251469130e63d8c8c88e726145868b3d104a2c6a22dc02f08fa00ec16e833f0d1610fc1bd95b708571914254441b887e09ec0048c0d0d02589418e8cb8882f188466843f7a8720a821f9cf792116450c407914e87d744d4398913686bb3dfc3988f7c809f0a2c027433f9c2a00ba045cef92a2e20f43aa402f811600bc16b8055034e0b9c335833f0c021e543c5878f0bce001c41b8050867f00bc04582d705ce0ceca2d808b005e0b5c02a81a105ce19ac66495cd2612023c04a83d9034e0dec56c833f12f21804017808b05ae0b9c5a18055011e025424e835d10421d521aecc6b02862df219fc17902865132192cb050ca242cc30c90b0862328ac5138a2912ba28c2187c0b717e508061908325060a0802173c3df15690aa65be84fa8473277426c8fbe840b19ec07582e706bd07160e28308805f00bc25041e1abfa064a0ebc36119b1066e048884d1205013e1b68bd110d100be027959d005d03f61df809a805f022c04a802f07c203f209ec43d170103f604580fd005e023c0d481a1034e016c027836f27ea1a3c33d83090176014433980d30386152c28940fd805e022c04c8053034e023c0d481a1031a016c1e591e90127307c6168cd5027a249c8489015211e1cc457183f325f21b1c83f812706be0d846438ba1061100be045805507be022c02a83d705a20a8c0278091005e0dbc1b28371119e4fd4299830506421a3ca8b866d0126334c4bc874b01fa421489c903708364452049c68f241e545c0c98c530af22ff4a3d80d32d22037c299854b196257ec55b847306720cc45c18cdd16e500be045805505a200bc1828321060e02ec04883d707920a8c02d804f03360dec1a181d70a6615740a191f50b3210ac203875701261adc66a80fd027b44fc8a0908503ee40da049c19318a6270ca6d844b0e1e220443e88831186246406f87d50efe078404987310e5e24ec102883921620c4409e4205924e0c3a0f0c4e3124e42fc39890bc83af0c1c0458055060a116a0cdc05505a20c841eb83c9054601a41d4814506c6026c06480ad2d220efc3968533033631fc4bc8103156e1f74a2a833e833705140c98c531386))))) (q (q (q (ReplayFast.packedGroup 6 0x26240a881bf016e16ec5b943b381620a24347867b18320c221a4c377148e475c9e593d927360ff20bdc02905c600a41bb813705123be471286e3279a485410f8559106a333416c40b1a50200a41be828902f6180401493550f7a06cc047808504be057c0b381551d82007c1a481cb0bd202c49948a5a8693175c2fb41b3836212acade8ec082f7097c0bd87fb08d905ee1448ef90052097c04c81b302f606c41e895dd148e35348eb82f9158e4bba144c7ed254a1fb49aa8288816702140af85e90166007a18cc7dd0d690a2634180290fda0df41bb8219026e1d8c3ce85bf0dad08663458c172c0a0df4b2d8a2311a6589401e87290d560a54a154217a5f606c40478218841350bc14482f505b20e9404891ec83af1d6c90e8c691861063e01495eb031d07060e08ba30ad6293a0e0c569042d063e19f818f00520f1c21187b2831f00a41e383d907ae1fbc345833f089e00bc3c68ae90a920deca7e92ed2b6e157c1c5876f0d561aa40e08755031e0fca0e0d5cd25a221e20c4c5bb14c9055e18c95fb13ae10344c3413b89ea13dc3dc813a82a3143c2818cc31632104c636414fa09e3e2c0ca814e813f062404f8b0e829f429c7c5919d082e438209fc6df0286019a06cc97b13c6277c9c789d8817f3cac9038cc701a502de19c9696805302fc01083df005e036405b843f005e00841ef80bf01b202dc3a48029027d02de30782250932117c0458e66805300bc366833f06f61e3401080d9079a00bc1848029029e4f343b081d706ae126405b8460829f547424240d9817e008417383cd07be0cfca3b94f30382545c371807f1d6e03641b088790e4e2de424a845f0446480c4648b8b0a06266a06cc02129e651dc0e0802f079a1a3c33d9391067e0c2401f837b23ea51d46b08406817f00bc01083df079a05e403f868b2c4e10fc22a833f0ca6053c1a480bf0c6a4f348e68305007e173c1bd80d91ac2215a0a7c43f041104fe32f8b10817f00841ef83cd02f201fc21f833f061205e421f802880ff1a3c3718ef907da592459640639f9e44bc26a913280530bcc3d94021805e018c05f849b093e00841838029067e0f2c21f945b16122eec1b0951725c620f41f6817900fe0e52031c021060602fc014833f079610fc5dd93d706c21804a8b9383240e05e414d887924060e5424a825f00c501fe03f83908213007428e84c680ff23cc398807e80430cfc1bd8029079600bc010803b010a06a40d0813f06122e848fa402182a202fc014833f005e008430095cd093220849c1852b09f605e40844021804200a40a880bf067e13ac9c192b509520ecc182815702f2053c2fc825f2a2e567437194cb0006544a1d9c4a9256a21e41848ce10cf61a3c0a485f9092a07dc2fc817918aa26544e58bc923260ce465d4397a38a1cc48e1433b959e2b4c2b68aca82a300a41e580bf26120cfc1bd81511e4653b431f86e316d247d20a8c3cb283103be8f480f109f902fe1ee8028812f482c86980ee80cf2df471a920280bb13d427b805d2c1900a619f802f0052127c03383e9067619ac98495cd16861264300843f182e55943ad8097017e11ec341882b0a3a0aa4084c75503ed02fe8e6847d061200544d7844905fd025e014806706760fa401793090c02573460b843f16860cfc0bc8449012e11ec37c406780520b4c017849f067e126405f868f1df219dc33d810902a211ec1cb830703ee022ca3d8d0900cd0e5e0a88109005e02fc014849905a6127c19f868f0cf60c2420595171df220f421e842503ee022c0c08247063615c41c8c3910a1e140c6604391943614044f9431b8636143c2818cac8637281c28089ea848f25cc4a88a79146a16ec544875d0cb50546084802f017e1a3c33d80291df21264a8b883d05a6127c19f83a9239a0c2420581f700fe0ee40a8853f0dd23d147d39015163a408a0fbd03922a23de484590cf0c420654668406787920dec033835e821300a405f868f05a60fb40c98c53152e00bc34782d307da314c24c8109030257f2084c68f07da5a0462940bf80521a2c19f8661087e57fa014c029005e0cfc01083e9017e091c0bc80550952434c084836110f230c4037831b0a1e541a084c021005e0cfc01480bf07d2091c0bc80550952434c0fb947b08f61a3c33d83b302f2545c229833f06f60c2443c8391072628e435381090be6375489784cd226507de1f4845306fe02341c9872303ed091e347867b2b3a114c1909207072e088c04685490bed08166f384c28313169c2dd8c8e817f02fc014843f07d20154010833f0d0606220fbd54312d2143c81c9151229e229c88d41899c06053e43c849500dd02fe017802907d2008419f8179087e11ec04bce03017e0dec95f8351289900a61e4802880ff452c2678fda80df40e48a8908b229e07dc867402980fe0cfc01782dd0076021c04b868f0cee19ec014830706f6101c8fa4029805e025c347867b00fe0b7424d951700de0a8c0108533067e0c241b0814f03022bc41ca88f30a92081439881890c5a211c01488fd0d96200488b8ef1223108168a584cd22a9062686a90230e7e41a20c0c54911fd053e04596890729025e017807f05ba126c01d806f00420cfc21f837b012e0c1420d8613029e10bc8fa414f81a63424054812f86be1d8ca3740bd8eaa399a04bc683087e1a2c04388170612) (q (ReplayFast.packedGroup 6 0x95c980813d01a24a048e58055253a1edc371860100fe0a6c43c825a827b026c19f809f0052095c1e3813d253a3be204dc09f2d1e027c103809b060a0df41bb816b1149026e14992a90136081c498809f06fa08645238a8b1df21fb4ad6421986124aa412c82f3259205e4156420781360a4c954809f040e0c14068837d06ee01540b581591d8212c40fe834f19ca1ec453a817918fe13946454207813e0a4c12c837d06ee05a4184867b0512173410c820685130a4c04f933701360df418488750b963b040b48259145a1b8c144839f05ea0cc4614439fa66e21d49548a5a8513025c184837706a60d3c1cc867f073630a4144409b813e0a4c1be809b26c6233a1cec6130e3a575a192d329257e481a149c09f06fa05ac149805503d22cfa149c32506fa027c0b581590525026e25880c901360b62149c3770dbe0ddc34596250526198421780eb05c50d2650a89aa86730fbc2868e3c8527291c4d2852c82cb059414983318f8e4ec2192c09f06fa3be471288cf02d63b040ac8169096207cc06481ed0afe007c16c80030c02129a129d00d237e134c8d8418f84a6063a156d33f291d063e1d59301011e2d2a0bdc7b7155905b6057830881631284255805b2609027e0b68ef902f6027c017833f078e0dec34786770cf630ec6848d61007e101c1af409f813e02c40bd816d08ce11a411087b70f6a063c467429780aa12aa144ca470e520a5c1d2418f86fa3be46b08305150600f420383a5148d05b60bd818f1161027e058817b0e6e015404f816d031e0f1c03f416da7fa1cdc234967906fa0ddc3dc8ef90c0204dc523827d185205b459f40b182f60f5c058428192f22dcc59a89970b5206241988982816305ec23487b706fa59e41f180b102da0ddc14487d108ce08840f0834f0fa608f422b809f119e1b8c3478ed306fe14cc1518281097a1d540e68551183a0f04192880504e614541748cf721750a0605d83a50a6608d425e87550aa230743aa853309462e4464c81990502145455994a9146d0a0639a90bf124e46c210cc35106a60862104d32f0c0507360e696a682f700a40bd837c83d309f498487b0839b1cd439c91c682f7385410481cd00520a0404f81cd02f608240f4802906ee0d4c09b821902da0ab20f4c02906ee0d3c1a981671d820ce40f48280867318042ec864d10621d0c8b442099c2a0822177c27d13d908260e6833902f20bbc1de809f0be215f4288817b041214cc4bc433980520ddc0bd8353026e0ce4020821886730bbc014837702f60d4c09b820902da086695f8c288413027c0148377069e073410c820885df027c014837702f60d3c1a981cd02ce3b04104868b2c4a251432293090941082630085d90c9a2fd4418874321520b045ce41e98d162784b12417b839a00a40f4817b02f23854a47417b8412027c01481cd02f64cfc03f804106ee04dc27288df26520154a26920726120bd413e825a82f708240f481cd067214cc0148377291e05ec53d8b4305dd0ce60e6809f00520ab637c948e841307a40e6802902ce3b04104828182f2523a104c16700520a0401481cd041107a604f802906ee04dc0e6893102c6059c76082ad067205e459385d90f261e340f4845122ca2ba400f808509550ce60e6893102ce00a410482819df2291c1798a6c841311ac22a81671d82058c1bb813718aa02cc5238b4309550786104942f285a1efc3e3867b0501073604f81cd0ffa078218cc6e32a2e34120f0c0291df238941be8377026e0784058816d05120c6452288ce86330e742734289919e3be409b835f27360c1405493d90d1d078677c86e3013258840f082d9279a333441a41e18132588495893cd0ab107360e680291c2a0df20e6c68b00520ddc0e6965b182e0c644d541cd85120c2404f802906fa07340b6853303c20ddc09b8339291e0d2448182f52d110d2617182d90cc202dcb12851715e10ce615183ef1c7a04ec2868d228513027c014837d039a05b40f08377026e0a8c9cd870d148a0a24b2d83198732589433082da851302a418292cb005207a68fa8376839b0784345802906fa0ddc5118039039a0b8a0f0c02901321a2c1bb9621039b1984adb40b785ea336a04fd2a7013d02c61be8a23007a233a04fc09f00520df204fc1cd0512027c30080290162015405b837704fa0d3c353873314f62ee4a0d8ad2816f00a477c86e3148e1a3ca39867b22ca02da0e6c09f0162015499f8289013e02c430080291df20ddc13e817b069e1a9c3998a7b18fd05ee09b893106be523c0bc81cd05e602de9cd8308813f00a405882891df21b8c04f8091010e07841bb8a2303d221a40148377026e0a8c16d817b2af20d3c05b873318a6154463f41e9810e0244371849d2a2e341447f927683c3027c04880290162153451140b782ae040c55b89bf06720cc406f8df3016d05ee1af81cd0541054650a839e813f00a404f82e2827738f406083b4813f0ecc0bd87b90f6e00a41bb80b105123be437186490d1e545c33d8349069e3b4c1e884771d82010424c85f7027623fc4348d05043e088c8f180b90176027c0a88c53072244c20a8c15106362bbc2b8824682a30784898409f82ae2adc081861b03d2054418c89111226230c45084e31112027a1e8c377069e04dc15185f704464fa490183092b7e14cc0dfc1bf13422c020dfc157156e) (ReplayFast.packedGroup 6 0x128c32e86c1199a47a2027c15b003217f411182210fee4ddcad092a70d12032c1f4804f06124d2c6b081d7016e19749bc84e12cd102dead9892d0951013e34492a72b420fa460b85fd044a013c32e84710db659a2027d5a107d217f411087f72b6607942548c4b09c100660ad80191afe00641be8377026e056c065804f08a20d3c1ab9669261a197413e80b7060a00f4192828513da26a4b4781671ac23b0419182e0816f197418482f3050a0bbc0b380b6809f0df41bb8137009e059c76084ab0cba1b0c36084bc809f0df41bb81370d12013c32e86c30d8259a425e86dd0bca1264159869513d9013e1be8145121209f4027816b016f3b04255404f92ee1a9c3998d1d15a616cc5bf8b6f0fb6255200cc15b0032114402780b7060a1db46a79669263e03440d2803d033e058451c40d1a4ee0dea05bc04f0032056c18482f9016e0d8c0b3816104363b0445a40b786120be41bd92b527060d5c1ff8ce12cd2197498f9277016e124c24584c7052502de2539283098d013e00c815b009e199c16e80b7060a1db42159668816f056c02786670032149c05b404f8032056c34480cb009e05a41b1803d01a21cb4069416982b6006402783050eda59a46a780cb06f617141f493e304424bfc93b404f8032013c0ad8689019605a460b816f0cba1b0c360843282df149c344816f10f208320b7d0d3095105a634483e927c6087c11088d917f259a497f852c809f0064184815b0a4e114434480cb06f617141ab83ff07d259a498689150ff20e2c6e78cae8033056c00c8cb507ba0f2c02787b3034a00f40b3819f02c211f42ec8a39105a06d475e8aed16c5013e00c83cb07ba0c243d9816702c2176476084a323d21b64040401982b6006433382dd0792013c18287b3007a12c406980a7269602de07184a8809f00641eb815b0cce032c184816f016e013c37285d91d822b9c57940b786c60b740b4816b162611f405b8c1a809f0b7402780e30aa2129a0b7c01907921eca00cc15b0d12032c288836300320c1401e80d11a124e6c6b0816f0152029c9a5822f07d21b942298c31041a34544b48a5d06522062117c305014e4d2c344844f27c60f1c3fc8221064608bc4f692ff12bd08be43c86c12d2228142268969045e2972068c03d06c655ec25880c918090066288815b019600641f484530dda032c0ad851100320fa41b18689041a03440b4816b162626bc52981d6841b27b459f81492439034637283e9061221e406881d705d22dc46e385170a420832068c4ab135e11ec2ab815d14a60faa00cc3090d12113c9f193e5078e1fe410f82210446034432e86c1140a27b44b480190db2485c2438a5d089a08be1949258803326bc32e962f23d20064a0684a3098a155c0f8852b08ad03469f182210d1214b497f822f2cd2145c068452d935e1544255452b891a03c45598b3519dd14461bd815b0d12032c28883e906a6380cb34875b0cba32ba288c3c70f6514164d182e0850b0a1438f4503914632ea27fc333065237345f044fd8d1205ec10f822104464bfc92696690a421724b2843eb92d22974372832907d612346e344f5873208ea279c993133215cc4ce44e385fe37d40578db4899328344f78a1912ba27421f1c3e30992283226dc59b180513262d28a18898f202422244c389fe14344f444bd86ee0b843068ccd04c9123659c8b410b6233f2242c4e30f0a230449a43858b6237342b68c3f1661093e127838488af041c4b443f38b622eca1aed581065a163a083ccbd020e0d721f1c5af0b36284a144c19116d6046c1f1415b8136032e144846901961a2c3f4845707e5032e242865f0cd23be43478ceb091a00a406594bf08be1c6410f93d9148d032e2428669091a197c77c8ceb2a2e567414480cb02b51236227860f0d79032e14480290195056e184802f0d7a0df4299803d091a056c684448d97d6019c0bc875512f1121622b875085130a24234c6891a890a26144845782ee00a2144c2890d161d62144c37d08ae56943a7808903121af41bb813708d200f48e6830517d605e459389790bde0a24b488be888d3022446744678e32575c34d801d17d5115e22b80898d12198cb13808888af1af477c86e308ae52fc3f981890e9e1c64a8b8c1300fe33ac0bc84670cca4ddc02a85d7119a353c30d82472261119e22b87f303121d44a5f95170e9e304c38b8ec10cca4ddc56e805508c33264251445786fa17643718ef903fa33ac184444b93ca275450f89b3130a1d7446344498f920fa2217c19512d9077e5eb81df02fd108e760847d011e06c220dc68b1951105eace888510690ff65b381bc87e7589c3a9865f13610fb62458c6a87c7129486982e087b31554a9243d1902a003403b41898cd21d42079c8d301e605ba078c5b103110176078805c8783198c25543b380fa32521d5c07d0c110e961e685da87471fb45fb42fb8ee20bea1cfc3c915310d262258900867b264c4cc857512b50cde5d5859f17610cc633086168423084497f42f5982e0d22156d47328e90a4e1bd804317dd0a2624682a884b711a455d846684af11a423387b929a108669fe8336842308a41188b36840f050c36f832483bf077c1084107820e041479f413d942a0e8a068c879167d02d60cb81991e95027e04f8d431af9027e05a833d1af9026e04f809b00520cfc1ec83d7078e))) (q (ReplayFast.packedGroup 6 0xf84011808d00321a3401791f906ca1c2437f91cd08fa005401d8729256a0042046c01900461a2c058808d01e71bdcb13865f17b90236058802300320234064c68b0b421bfc19882da811b008c058967900321e3c3c5868b0d1a05e45438ae9019247e404680551262373c45e40c98f161e3c3468a8715d20a5a058c01900461c1401180190d1a00bc05880bf8d161c242d086ff08fa0cc404882dc8163008c346802f00321a2c058808d982e1c242d09565011902c6346802f07d20d943848605011b4734575847c80ff1c6409e404f8cc20a3416d403780aa24c484090c9224e3dcc0868d96804700dc02780191df21b8c9fa8ceb00ce008c184807f01fa587a03fc0370032013c77c86e319d6019c0118309007a1a3c1b5920f27ea05dc33b959d01e6119c03f8179053602340b080b102be0a9c3538e5481631c9c3d889c50d4e11d4895913521063174865408d8032013c079803727ea05dc77c86e319d6019c011959d061200f41b5846700fe05e4a8b83bf129e2622033d1cd0611008e01b804f00324fd40bb868f0cee3be43718ceb2b3a03cc18483750176014423a80672c3e008c16d8087012222943d68399074a03245224067809e0064ace868f0cee00dc9fa8ef90dc633ac18480bb00a211d40798067165a08ac111823f0f7612aa033c30901760dd40bb8067193e063c042808f26fa342420383d506bd019e02a827d00aa05e44668a51147629044ad8957149900de00c85530032153c01b82a300321c0402786e319d61a3ca8b959d0a66019c953947b0a9617dc10f822327b2108490181be80cf0064380804f0dc633ac18480bb00a203cc1ba868f0cee545c3838067016219bc9ba82ad011a49dc39191f4816303cc1ba806702860064380804f0dc633ac18480bb00a200dc15195172b3a14cc6b080b1012202fc09f83190eaa0a02058c0190e02013c3718ceb0612358401b82a32a2e5674383853301e6128c16c81150ffa095c12d87552656145414040678a96006201bc0190e0e013c300803723f2059c058403780321c1c02786010e021b8c675868f0cee545cace80f30a9e0dd4184881b0942015401b805b031e101c684806706be2facaf98804822b3334132841727920a82079c04f005e03cc8e688ce81e70064027854f005d013e00c80f3009e198ca9740fd813203f2027c0f3009e1a2400c8c012a5d044e0dc826a82073b041ba40f38032153c0798667009e006416d87012cd2191425040f3803203cc32e8dea81e7013c3448c01003203cc02a95a1031a14cc484870102ce59a40c78191094219142458053096e152c08183051a120dd40b7835e8207120c0bf9125224e447c81991211f9a04cca3c864b116d03ce170827b0012018cb3486cf0da203ae23884aa80c7197432284a6809f00641b8806307be013ca978018809f14cc031866705460ea4344801906ca0f7c1ee83d70e0259a498695b303222dac07982dd0e3e222c034849b00b60244245804f0a9634046b48141080a11345b9897907c6032c1008a5d01d602ba079c2d1085503ae2d780eb0fce136c196811281d703ac62440f194ba035c5338c07065a1e22075cbe718e2190464740af865a299a031c01906e2018a04dcdab07e62b52031c01900c61974369966880c7006404d82e700aa023c0428063038609e4289406381360064173952f16d6026c02a81a1035202140478cb52b420e7c00c82e706ca1a2438081e50f7a28e41848459003e24bc02a8085011e007c093830905fe0fec02783410c66032c057853300c502be35381332331018e0578cbf00c502be0ab810312d614348e190bb20ba402432589408137006405787f7013502be00c8365015e03ac21391d503c903ae00c868916d602cc255847d239a00543948d2f2a5d02be00c8365015e086c2ea80cb16d6100c20283050392041c46880190e0e1c0425496690c8a123c43c8994819703c459a8b3b0b4a2cca057c019015e0f84a9780b38032153c25540af815e02cc06588790d4e12ac19e91cd1395032e00c84a923d20f34a9740b380321c1c3809669095219142478cae815f00643fc809b8da60792027d25719ad006606580190d1a026a00cc15b003202cc33380870122013c1be837717d202bc5b59164815f02cc0ad8667009e0b6c34483771bfa47d2027c0190166024404c808702b60f5c0758363022a02bc228804f0e5a0bcc4818869026a056420282670f6a309407941158fee5a2c9bb8c10815f03ac1b180b300320e7c04c808702b6199c08a8b1302d6240c76083bf061e0c2405784a1010205ac2e881f502d2123c5044169925a2924665411581d602cc1eb801905a20e7c0488099010e056c33382a30d12032c1338e1502720454a8f819b0a6605a40b695f919cd05b6af684e30ce60c220b4c6e516b503ae05980190122021c0ad866706f605b4075816882db0dec0d180188167006402a808f010a06941bb837d026e2fa4a8e808f02be05b405941a580320154042808f0352069c0d0837b034a2e841aa8c810611069600c8055034e0dec0d1c39f23e9067e0cf856d0991067e4e78a03141625744f5416f80aa0214047816996d6101a071c23f2695034614f8174809f100439681a28033056c00c804f0cce0b8cad984a90d46038a027c15b00325a2c3fb804f06ee0df499f82e10956) (q (ReplayFast.packedGroup 6 0x4e7c0dd875d0d32035c1a48c1309122e7a046c10d0119023ea8b801500220c1c181840b27ea006423d8151126102364ba899f131a263c121875d0d3902260088425086210fc01b8015060e102c3a8827d003215f41de80890a1e26fc55c8fd4803304344ba899f131a263c12185bb0eba0062044ca7b0b461ce439a81991f4500de008843d006d010e1948be4806f1a2400a8011060600dc1b48373008656846ba81b101c653b4369801503720644b34888b0916126c02981331555010e008803706d210c43448015060e015413e819116d6010c014802302361c041ce8931021a27da021c6fb0f2100de008842508621a243468015060600dcad0804306ce059c6ba8ec10bb20224683858d0372014c59383fc811314142524043806e568400a80890022109421886890d1a0c1c1818379032206c4042808f01c6010c046817d128a4f4c1a894991322434c10f822301720aa42568133039a2e345698bb116a222cc5dc408d80220054038c42523ea0de2021c0e32b420de40d8808f010a06440dc8d9b21a60a6436284a10b1a4f4c1a894990fa6087c11182a9017212b4021807109fe26fc246407188ee01c44df94790a924532038c33306520d741278be08087010cb33844a808726fc16281cc806f0054044801108621a24183805504fa00dc0148e15051100de00a801100aa09f4044842508621a24346830706f20d0c0c88b6b0052008cad9811b06a64b444988037021a285c4ba899f131a26743f0898a805301541f8810d041a24c200ac011087a010c0088071002a0dbc014401580220dbc021865d2cd21b0436180150d120044038836d0cc6568421880a10bb2024c24f849d03d619c4003826b053e249c046883121190286ad08093093e0e2493c409389d619c2021c01100e210f4021408d801211540ba82a52a4d01c63468070808700441b7804300220dbc046801106060054344846916d65684212836d079602840d4809301620c2c351923726964d24b1892fd0456165c065845b026651e42c7819f0666454c39891548163024c00a80a1011e02140d081a900220d841e5836d011a11a4ad0818d075253b405880b308fa02da059c08f032211a4ad092790936222c28f851b019602cc05fcb7d250502ce05f9478816300440c8840b072a014c2c68565111602cc28d80ca81270054050808f010a06a400883cb06061a245b595a10baa17640e580b10126366c9f08beb1a7d024e00a808f010a06840d4801107960db40c685490942014c04940b3872a4d3c05940b18bb204241a040a1802a0f2c008836d011a0c0c183868908d256841d4840b095212ac9c191e9269621e406080c9020e032c57685b31062271c28a851b067659a41f68133014202c2064c4f302922652060c0152b420c5a05fc397026643dc39890c121ea0a948a940b7a9da034404940b394fa140c15840b196f6210c15880c1273102861c2848c811b10c400840298052113c307404380860042038c4390f2e00a2021c43100510056008801508620dbc0144015802a00441b78468802b004455484530dda005200cc98f0a52267a00ac011087a0054b458019167e006400880550d1a2aa421e801506da0d841b783030b1a0dfc43c8ae5071e1914b3485210196081488e4019802210f400a968b002210f400a868d00aa0c1c00c8d1d1b56041c1f8401980221a2402a830310f212a40a48ae4802b005434480111552305c346801908fa176400980430045018e7ce900d01fe4542021d5b30c261a8c14e805508622f1405b40198a920056017801100aa0c1c181836d06de010c00a86a317d611a4181802f246e4d2c076862f2692115455482952cd21b6c292847110090056017805507820054008836f06da10f4218802f0d1a01542058aa908a6018c04680710d860062038c0552d1601c2046c68d0022102cb3480230cba01c614f883102ea2f7c0de40638d12305c229868d0bb2175c011876b01d5008e3fb96690cba079200ac01106de00bc234801106de0db42ae802f00222aa4229843d0d1a015400a83890fee12ac00cc6c10ce10056017868900222aa460b8361087a1a3402a8307060659a4986865d2b66162c0318a908023006401180150192006401180150d161e2c3c78011011a01c40588ca70d1a59e43ca85a10dfe251ca258c57243e58c43aa822b08d60c1428981de811b1bdcb13821480e30154011801108aa00643c7878b0d1a2ba405987c900aa0064011878b0f1e1a34008845515d202cc00a9679126211543c7868b0f2a168437f894718aa512c90f9631060a22ac23e8dd10205005600a83dd0032008c3c5878f0d1a00443458cf108aa2ba400a8ca7031a00bc8fc879506ca1c242d086ff128e473423e944b038a29bc100803b0eaa491443c8db100e1005601180190d1a00bc00880bf0f161a2c678868d005e1e3c00a80a1182e2b0c1b2806708920c74507846c802b1e2c3458cf10f1e0fa42d0894709d90046011868b0032004407980190046023400880b101920052058c78f0f161a2c6ba89450daa273200ac08d002200542118023011a22e4346817900220064653878f0f161e5437f96250162179c1168451000e0a9c6f28e551cda144c5e485ab13b902c6046802300321bfcb12931f002a1e3c3c58dcf0022329c089401580321c240114011811a) (ReplayFast.packedGroup 6 0x540109469009e545c02e8391011656743718ef9087a1094218830308160784596921f028e08ac11183b903e217dc0118599063615c44b98951062231646048a8880c306047b5405da3060044218801505460c1c1819105213a3f8c8bc862109aa09cc2e08849267e2174822826d0a7e0c2c7b58c532d122bc40e68499030100a6014801d00220c1ca8b87808053008400e801500220c1c1818029013206c495889a905b2128c0aa816300ca007ca8b80b88053004421e84310042007400a82a3060e102c014805d074200dc0f08c5301be064c1dd857704723dac7ff8af1020a487428a848901b1017601480110862008400e8015060e017401b81e10e6a314a02ed51707e900a600e8ef9002a0a8c0088307005246c4129818b0a6a14f48e2828320c100a6008843d084a10c4010801d002a0c1c181840b00ba00a49a481e1028e04ec29d8ff880bb004421e8431002a0a8c1838c1d1a461cd409d81e118a5013e77c9517107900de107850f1c7900a606f86e718a5008600e80210021008e13d800908f6145428c806107ed0086218836f0041007600a866700220c0c21e808d05c60264048801d0d46013c5f5966929ca0574a8f401d802a199c008808d05b60b8c0488099010e10f400e80292b66008cb0683532a3e538a014c0150cce0234171801d01320b6c344858d1c5e26944d7401d802a199c04682e3010e0b6c00e95b3004617f4044960c803b14cc00a86670022064404682e30122026404382db087a10c434482a3060e0c0c133803700521a84612867d00ba5264058801d01960aa424d8b7314ba25a428680af0a89017613d80091c5e0174154851d013d00a600a80110cce0234171809105b61a241838303014200540088667011a0b6c344803705c60264218843d04ce2dac13d80090122021c0348425060e0c0c20582a10052308c2608515012500a6680821101961134014813b201100de00a80110cce02341718099086210f4133897716d6064416d827b0122021c03484250d120c1c181840b0b3227e40e58097184a1f4c33e80b11c5e01742508da9250612b423b80d5016629744b480370a1a299c49f832d0f5626fc9de8cfc806f00dc89240b387de0ce41278e3c8163526425d82f4812f2e3c2508da90a2a4cfc222809706f1028614882f52cd2146c260409784f6002449484f5012724a4262801d0a8d0236008843d084a10c400a8667060e0c0c20583a906da0f741b7819116d6023418586a3246e4d2c9a4811b2c660a34168822b2cd20e2448b80cb08b6041ca3c84a92656145c04985730aee2112049c4c313f5023600880150cce0c1c1818c8905ba024404695b30bfa5a2c350869f09fa089c402408d802a00443338c8905ba02441ee843d0d120c1c046858d0bb211f44d7848f09120204b3485210981023600a80110cce322416e809100d20dbc1ee836d075210f4212843108160234b3483890aba145c28d851f093602fc014c96914ba035c065844d01e2228c014408d8a66199c0c8869f0e3e191c52e896928d6122c06b844d0aba25e42cc8037865a00a64bb8c7314ce00a43ae87d912de2bd2014cc7326f6299a00cc5dd0bc2178c6554015802210fc01b801500220c1c00c8055093e00a4331865f07ca545c77c8781012605e2014c0370032015401495a10c0100a601b8019093a015400a86010d12197436186c10c2e07ac014808d0e0209aa046c26b123a1e7a014c617054e19c200cc0150022006423780370052198c181845f04461fccad2808d063e05e43d89517044a1994183959d09ce304c39e8781267e07dc466895114990236331868f2b3a0eb40e94019811a00dc014865f0cc60054008868f0cee3be424a959d2a2e0c1c181840b0862109421e80190142074c04b9699264d0286190817921163de47ea90cf005a09c44088692812f09ec04b81d3001211d4050801326f20c2c596823101860d9c07480b50b4502860e9846706ce0d445f5937902f201148458f7922a22334a63408d806e00a433180150f620214a8b80970ea902164a682b90e99014e0e08970805300441818015006e021421e8425005211bc183840b0c02014c00c80230bfa24c4044c22129d100a601b801500220c0c01480538362059c30084230d121974360805305c100a60088303002a00dc04284310c02005400883070d1200a2042c1e90f621a2432e86c100a7185c029871d03a5014e02981d3240e08c4a744053abc24b3a01bc011087e021401b808d0022022402a8665092a00546ef80a10846014a042c015011a00440448055294a4adca828085006e0c0c0dc85eb0fe6023c371875526924df2047c08f058e12ba047d14f21160b04892408d8022022402a808d26aa1edc12f93d30f7210f42188037002a0c1c1818ef90dc64b8c0dc8321011e0dcc2bd8216811b004421e84310112015401b80150606102c77c80a1037212540298423243e153c04640538942014c555897906e623c2050c0370dc63be40448055010a005414e8093847e2cb2047c179137e2ee44ce8bb515a64d5c5a8408d82f210ec4df888c8113022400a81b28113004421e8015002209f401b83070606102c21f8431084a0224370836906e612a4255847f1346545c046808f04261e64190951907622a8c0bc87d7119a21bc5208a3f144228ec51e8a431d22)))) (q (q (ReplayFast.packedGroup 6 0x7202ec00908a2114c2278e4f1caa0e045aa8b56800f0464681806301861c1c1b880070f962f741b98b6d01ea0024228844f019e1a9c07e91f91bde0174698406386e6001c08c8d0306e22db407a8451089e3a6406786a723f21c2407e8062800f0464229844f022e340c003874707d1001e08b80951a0603d408c800901760acc06791f9000e028c01a87a710a22054b238d2d01860dcc0048451089e1a4c38286a71a61045e08c845306d6002422a844f022e1d1c0a382b3138a05240bc8e531c9e349c1c08199147905263e595c6828f045c3a38119093a05243e7823708aa113c153866509f6198c0bc81ab1ccd045e08c80bb028e12746a48371054e1ef41129215022e09aa0a4c11900a9051e08c83710f7a089415989c5028e156ca9485fb167d051e004827b08aa113c4e282e102f2295a08cc37101760a8c08b803d0272046404c83bf12050466a2886d3001209ec11282df24c219a438580ff2a3d045e299855b03f103f608c81170dde2a3407e40fb8c22007403e868e8167166c2d28bb2812715fcb4e4063801237b4696805d81f63aa2022c30700ba231403f88df09ca011404a8d032baa02c418293651c4612a41f490d309c2302c1d3405d808a340c078809505c601fc18280cd018e03fc34586a5118a1a0ca0f95d5296a01741be80b30812291a02ec8df1a0601f428d8d211422150c5a694e9126245fa022c07f01d20c1c02287e911ce018a022c07f01d2031c066830702960c1446f93651a0603fc345947f012a01f4341805d0546198419882d914d60a8428b804501260fbc10783b50a1616c48e28f99097e42ea049c09501ea024c840922d1ee5017604a95d500fa05240a381e911b6150c892805d22fd052e272868b28fe0254681807d005e1264aea80b10296589447d863b07d259045ea414b8c26018c5a141479a0601f498488f880ff051c03f81510f361e4c0a5415184f600243c6879300fa0b4c57487411a55052e13d80090f1a1a04b12818518b5051e04a8549095501fe0a58151028e1e4c2e1878d012a0554345807d023e338c54f830515d2179ca31874100fd0556345947f0f26340c6078adb07d1054604a80b1117d051e0a3814b8a9a1e6c1be414980fa18e43a2866b2a02106a0a3c78d0f261e6c0a4876f0122155c0a39624829302546714147830a32e20a1c02d18810326064854282834fec49e413f889e35240bc85fd04d501ae006806b2ad904f60cc87390cad04ee33b8474826b14e40ee80048267188401382bf04e9049e35d81fe824700bc1bb411b81ea007208ac11f0039044e02a810d9a060072084d21b0009041e04a801c820b1d7420881e68207033c0f740ff8306110c00840fd85b60152078c2a300aa09f2075c0eb01e10236046925881e7063402a40f1891219f49ff84fa81d712243dc8c7681d3340c9d78055023d038e6818055024503461b692a701a1037e06f87e32aed037e5d787dd1761034601080df01a20574a5e924281bf0f6c6818b3e81b3118425540d180fa010401740c99a0601f441d83b729ed030e2278453126103063d49366817f01f400e40b98482078a05bcd0300fa27b452e832b2a8502c608f80b1013e02dc16983052baa01f4063802f00ce1264b208868816f027c01e807d018e00bc16e8ec10167057404084a881630db404fc11f274e027c169807d005e1264aea9641179e4e92057c5230bad0286131938a813f027c16e8c8905ba047c072828b274a0d649f4409fa74e0dea04bd1ef09225902049cd0300fa5502048c07d005d02361578f66811719d4a6c4089866e2b4a043c61f05c50206032801e80ff1abc23c4063a4ba1052030c5d503a9017656085b117a5013e11a86f4806f032c2ea8d628047008c89d402ba29e23b48a14029891220f2010c1a700a90076008843f002a00441838303003a1c9c334802100520b8ca34808701221d4495b94a50882052cad295171a0200dc9038223088247e4045802b0406032c8a690bb2386190c8dc403780220054010802928d2007433494a50296545c3a882e30122110404395a505b6026418386e301160a841e7921d152629da010c015003a19a40088307060600dc01786e32b3a545c17180910942008450e8beb11ee148c28c85d101010086010801d006e00540088669005e0b6c17180912a2e1b8c18383031a820da403f4037802a00743448669180200a600a83df0039008e29e90388043005400e8021005e0622010c469003b0084011801d0a9e4fd2011c0110042007418393f52a2e152c04040218042007400a82a300220c1c014951728d2008c01b804f013206c44d4933f09ee597c3aa404f802210f42128431060e00541518021005251a40118037003a102c027808b048e0e444df849f119a4cfc47f8571063500de8458fd522a244948a18621005a1cd413a88511096205443b88951ef2127c403914e804700840148023002a57742114023802210c400a8021005251a400e802300ba00dc0f0921d15e10176011801d0052004400a802128d2013c23b82a3060e01740e68735093e42fc7ce91bb00c60134916405d802210f421284310042007400a840b191a314c23984ef03c216ec3ae813b041e1f5c2424023803a00a40088015004251a402784312a2e017404583910046064c578857700c1008e00e80290022) (q (ReplayFast.packedGroup 6 0x1784075810b165100a60ed85e30bbe17842ee8b1716662cac26a8ad10cf205eca1b8a3317da00ec0ca8b4e802f009c2aa8b5f0bc6110400b803b169e06543698e5d154a1964014816d083254bca6a8c9f096625920b6c5c7004d05ae0138b5f0bc617743f585550882005c01d8b4f032a1b4c72e8aa50cb2364c014871b152905a601391f916a500662f185dd170e0062013c027022d059e57c8b4509ba2d4a013cb5d003a02fc18285dd163e2bfc04a8b4f0576009c1388849115e029456886792a7a545c1d593490142058c5e9802f000d058e02291cc823b340c02a811c82c30a8c6818055075202120afc2a301e5055e08c871081f321840138588800f001c07c4101800e0402049c0070125040e0038102810f001c0434143800e13a20a0c0070c1d04fe00384e68277001c5474113800e1c4a084c0070a1103f600386f281c7001c33940e1800e193a068c00723fd032600384748187001c16740bd800e08ea001c00703da346c0f98002815f098c13087fc814701540688cde813b01f406440998a3202ba039c1d90212243a031c8790546044a02ec0070f2a2604300959d02750146179840104560502020d14f0c56450a004c5691c6d001e039805d021a001c004827b08aa113c04c8063017e014416e809517fa0104b44405180c602fc028800904f651ac086800704661f2c22a844f093e19a4671856515e101ce028800904f6018c16c849f05b5018e11b822501c6007202ec06300ba04340038051001209ec11987cb08aa113c03982dd28d602542b281931ed615acb39407380c6001c11b822508aa113c071817880c7057c02ec00700c601cc03e866700b901ce028849f000e08cc3de82250f96115422784990aca338c90a96731ed6159c5fe405d88aa113c0bc8051044a1264331813e808301443de8455089e37241f38a80800f00246f280070556018c739400780ba394c0208e7506de010473a80511bca028c0398e730c3a001c6d2805d1ca60d94727812d1caa02f42bb891f1282077404e40bd9caa010473a80511bca001c6d2805d1ca60d94727803100e639cc13b885110521874096956d026a055c04ece6d2a52359a039c0411cea001c6d2805d1ca601441198451044a08b4227836f1caa545424f8d27035a065430d8709239a001c1168225008239d402895151b4a017472983651c9e04b46f280091ace01cc0ab809d129609a2051c0071b4a017472980411cea0144112822d01461d1c1b78e552a2a127c693823308a20894227885b032a4a42051c00701c101066f280071b4a188402e8e5308a6113c29f80411ce6018c5178851109e20a4482951d1c9e04b4a7d95091e921c9c0c68d2705ae0fa2031c051093e20b2020cde5000e36940188009055609dc42789051236058a003c041000e39d2020c05d00c5001e6f280a3000e010473981431acd010602e8e53000e359c028800900821d1c73a8621093e349c733804b0179010602e8e530082030c16b8d268187001c6b3805d1ca6002402583711cea188405e8e6680830144020805d1ca608cc22987cb089e12641f4856506da0dc40b3816101fa09aa02ec05d1ce6030c0b483a92a0105a602e8e7307520144004845108a6113c0b582a702d2127c69389c5033228f452087050702103c72783691ca905a602e8e7307520144004827b02d105ae02e80c31ce505a624f82d881870ea4028800904f6127c16c89c50185017602e8163aa3a393a02ec649075254140b4816300120d0c15a8649075209ec16d80c306e6058402e416980120a1c73a416380120e046d28649075208cc3de822508a61f2c3a981af0e72065c538414380121cc40a1415f8f9e29220abc1571b4901460b180510176057a0b1c00702bf297c00e415b80fa340c526415983b23f520abc1d91ca905560ca833482a302fc017414b819e10f466f4149806228bca8483d110a1051e15f9508801b0ebc0068b2e827b214c449412380fa048a03fc79500fd049e9208464824730dc08cc095185503d604a811f0d1a03d4017411781d20072080c65f15c103e621f868b003a24e468183b3019e03341988ca5008a288a07ac305087e019c00e87090089039607293e8813f0de41ad91f4802b02fc00a802f2096027c82c90210c46007407a80951e9e06646d0409fa04240f415d82bd0201005604f849920b600547a79021009a4184531903c813f027c0838f4e813f40f483381171f5e01a405f91cd0236046482d9061027a412c00e8045013e1a3c5d4902121a603e208bc0bb022d04661c19020822f01a408a41019e9e419c00ad021012a005424f9059207a0b5481382eb1092215415181011f5e0c14818830d1782127482d4101893e416426c906081f3009c8309027056e18b4093903c817b0404b1f4059aa82340c07c4007860e001c02c80bf2a3a048a051c2a3105a0084153405980b2340c05e80a30f7a4d5207ec7c508a2113c72a86a7074611f205ec16100b3016405e8237044a038a05ec09900b202fc00387c508a21ef422a844f02f2015473a80a303fa07ec7368e550f3a14dc416816b16cd028e05f8455089e01640bc87cf27365a4405e40998f7a13e202cc0a3017e1f3c11b87bd044a115422780fd012a026424d92151a9213ecb44805881fb338c00e40a3800e1ef43e595ca80c70dc47294007800e) (ReplayFast.packedGroup 6 0x65c39a908b0c4200c429f86e11cca3de40428021001a04cc0a383c5229e2144427812b0252093400a8829120a3f54002860301ee00649b3402b800640e4845802b054628bc4288829006a3de40168f49226204b40434035800600ac370849f05a201ba015c00320721b84015911b06c244c40168f79093e0e7c02a914f031a06a4398806f00b24bf4312914c805b000c81c908b0a7e1b840ca8021229e00540398fd48057422c0019039025a00ac413884f112500ae0019039211614fc7a48e1901e63de2010c1950a7e016a001c04f229e000c39c8731224a0dc48a84003806a000c2a891cc800700d48fc9151267e453402780210056422c8a7861d1cca000c8458fd5005a013c0108277229d000e427884b120a21dc37585ff0caa1dec3bc8002806b00ac89d908b009e2774010c2a317e20084047402b9ab223c489d94510da614d48a6908b006a013c299914f0f2a0daca9283710e4e23dc620808f0056433c1e9864501260ba2027c079009d027602295be809f385405f809d229a422c89d8535014a18ec4ee82a3010a01546839309009e00e40ce932713ea0bdc10340a5a11604844ee409d803a026668180951832047a001c6270c52000a03fc08f00fe40e2043c361223501fe845913b1a76453a03dc78b014d01e600e807d067d01d63c987950d1601d403e809500fe1e6c03c881b000f001c07440798232019a03bc40b1c1101c604a84aa80db00c406d807680b314fc09a877d0411015e0598057175900ee0a98bb30b6a2e5201bc01d006e02542558131012a1b3408f4037806e02fc3f987ed003a3be405786010076039404a80a1023e57546ab8103060e4e9404c80d9267e01ec058837c807704c400e4037a6a60072014c5612655006e0748015a39a0074063849f2baa01f424c803f005202c400d801502ba21a4a5e964117b64c240918eb6803701f4a0894d50c01005600e849f005202c403c80c70176507c681807d015600ec41d8543002a006c26f95428037127c32f87410e923adc09d811303e200da00ac0ab003a127c01480b100fa00ec2a18d03107601e406380bb283e14cc18580590e4e197c1e687410e9204ec08981f10baa032c6b192772c5e0dec00d83010a621b1c00a8fa11f2e3d347b888911ebd00560ca806d002a53fc80e403b803a048c01d405980fa2d0c9848bbc8077007424f8029016201e403e803b261202dc0fb403b803a00a403e865f0e821d2409d813e8053007406380bb093e5754681807d015600fca5380290cd2535401d8be30a0e0e940b280590aa20294038912502aa3e12038c83b0fe2233202cd4a7013a058435380590aa202d202ccd0300fa056c5288a21066a2034525403b8aa201c41be4029803a031c24f95d500fa126401493092c8221a4183837c805301e400e80c7093e00fc32482d900b200a43e8828f007621a41bc4059803a0cc403e81631df100a6a53941f1a0601f430a82fb01ca291c043840b047a098c0148a5d2a86016434c89b880f30074063849f2baa507c03e8499007e145c28c921d083a4bfc03c82fb0aa219ac1af80b106f102ee067801c8157007424c83b311b502a60dd801f111e0fe2052d045015241040558fa90176410c05280c501a202f406184b9093251b424f91cd0a2a034c05f868f1162016481940d38b2a022a068c0ab1f5202ec6909042818b02ac7d480a9208247342cc89b6818702ac7d480bb2a7a410a05ec1311b26120205dc0a9208202ac7d484cd136e4732052d0330152029482040ab8176045a054c4d91f52132c26b90431bba411a053c78f0185029605281071e8d029608b9049208a0b240539043099a0294823952904960052053c305209241143598679003a34840678307075601f449c8d4f232640fa052c4cf060e3ea2049c7a11659022e28d808b0cbe1d92045cd33095101ee1ec87951df1017e08c936480b71864161814880af16bc5d3401980322262021c3270666010a01dc39307360b62014ca6700ae15bc2bc8c848007000c48340278006210200fc00304390066001880a802f038430b400395fe00645a78003002e14f40ca816680332bfc0b58003002e14f40858b46802f00a45a9400396be05a400b802716be00f42a980190076017c00b803d004e154c01d86d325ae04e400f837100064984049805b0115000e01e803b1832547c2fd80030f6e525202fc017004e154c36992d700f6029c05680a901c603442b18c191de61344773403b84be0964a8f4019802e009c2a986d325ae031409c92c3007a00641b580bd043e07cca8f825d06e6086c01d801f015a02ac02f88bb10ce214c1a28de91be237fc6c78de280bf005c05580ad004e177402f896b0f2a4d6202fcebb014a390201dcd61002d006600b802702724b0c01e807b014e2df400f801900be14d401d8ef2817b005c01385530da64b5c062803d017a02a40f680d2817b005c01385530da64b5c01e80bd01a20efc8f740c5827200f4681951f03da07cc06294bd030e02f20b5c07b093a2afa0b3c5e10bba37e413f410b839e2d7203dc02908fe041c251403b9832340c4a74029802e00fc03d8026802f2be400b802700521e542698ad1017e545a014c01708ee059a00bc16915f22d4c5af816b002e2be45a281db004e178c2ef80290076042c58a403b95f22d140ed80270bbe))) (q (ReplayFast.packedGroup 6 0x1664098401f84aa01da008c0230022026c2cc801f15aa16940108acc803f008c00885bb0b4e007c5d6402380222bb456485bb1735007e008809b0b32007c010d65f144256942c080230041007e00885bb01361664b2f8581003e166452895a5004715c40004011887e00940118027169a16dc5ca80110ece1a2c01696270a3603f2016cd03149600ae00085150ae22e7a013c023159e00963f68082804716c46df8daf021a28842b785151595008656585151599007e5d685151749002e04a82e3095612a408f803f018e002c03286450102007c1a684968017047c01f827d1a064a1c00593b10f6e4d4c4f6401f812a039c61984a90956019401f801f24164d24056868528d247a452c8616803f0254254893921a5004e25180150951003e05f805c8007004c04b400180062ec494080bf176a2dfc000832f16a229ec0118157003d00060008003176202fc5da850f0a0226745c680950141000e0128bb50a16008456980031772003c0828b6e804b0084569800f16de06ec0018bb908221f6403e81711339003e00e800f004a000c010807d003e015401380d52485009e001802100fa007c20f826108da1ed45dc8ad3048a2ed45ff800f004a23d452782fd16c2009c0db811928dd00965a88003177200845698d03133a044406b8bb528c20b34021400f800600849fe801f00fa046c4ce400380422b4c2f6868d176a037c012842d000626743fa800f00562dfc01688731e760bcc0db821f04522eac04488d7128623ac47783a9106620742148931021e02e40349298805b1a340018bb5133a008465b8ad28057000c4ce80250d1a2ed40108ad327fa32da007c21914f5000e012868d176a51fc5bf8003065e31545a84003a8fe2dfc346802115a609142f68025001e049c44c9269030a4e545a8802b030a4e545a8889d10fe227c007947f16fe111c6818a4f085a0b94a5a9315085206dc1a18b61070e05cc001402b830a340c18a86b91719003ea3f8d030752003c498402580422b4c0128b990b5a2dbc0dd868d176a091423188eb106600ac55c89c11b3e293c45c8b7e805700945cc8d03187100965b785ed0d1a2ed40158b7f28fe1fd44ce802115a604442d88b510ee623a445888dd078e00945d59389276612b45c680ef289500ae0108ad3037617b434680df176a103428585b11562228c0a283a9087e2352012c7670b8610d2010c021023a2672010c02516fe00ac07f8bb9005a2d440108c14805b00945bf8251005602fc5da80ff09e22ee2015c0bf0046009600e866f086e340c06780a280472ed45bf8a7b065e340c5a88055282d008620588e100a24edc1aa80ed186a333a00fcbb915a600940108bb516fe025400f832f24b62d4200fcd0300422ed45dc8b7f15a6104c12180230b76007a012c4b51769008e5bf80231aa22672011cb7f08264d9c44d89190262274c2808bab171a16f4075805280432ed45698b7f17722ec49cf899d1a06104c121850b0b3a30fc0828bab126207445b7401f90b24daa006c37d001a288a00cc0950115003e21f965b2c0a1c84b12400d807200f408a400b8e324ec2004c037000b018c03e8c9080070c4c00f4001801a00148a8854f000a45440008365001a002424d9143000640e48458031001e453c892808f0e725582004c00f229e3de40019039032a2fc4000908b0c3a00148a8800d06d247348988fd500da36840ec806a8003422c010800f229e00148a8800d000640e4732911b025a0024867801900463de45f8819510c234f407c884910a2450c42e8125102a4734369864521a647a45db80011faa185c185837f00160124023824103b219b4176834706961d7c0544023803253f40064009a236000c81c800f229e00c4155827710a22054004842f1ef100260019039001e453c1378031055609dc42488010042003424d80552286063400492348043003c8a7800d000640e41518021219e422c16e80310936450c011911b04ee09bc4248801246a15c40044023800a4544007881300430064151800f229e00340019039211600c430e80231ef200840ca913104ee214440a8bb7000201ac8e681588047000c81c80310546003c8a7800d09360b4402091250e72232a010c00f000a45441b782e2803300148a8854f0019003e0019039001a127c7bc8025001e4494845808529c2214440a88952401003e00291510e8e003c00c80bf26110066006849f1ef212648a1804d000640e40ca908b011a01b2007c0032072003424f8f79032a422c15182d3219e012c036400d800640e4006800f003206340cb805505ae449200cd13b2116000c011800522a240e400c83650fca446a00cd08b000a4544007800d000640e489d803300460064413814d025a446c1b49131026a45342a592ed093a48744ee89c902410066454827e801f00340018023227640e4845800f22361f940af89dc801f000c03f800506ca4542006c00320723de40ca8023227600148a8908b0fca446c1b287df224900160019039211614fc002913b04fe04f4456400580560034002849f011d00160019039211600c40159125032e188439a86e106f20d0c29f8e65145e0f14a84884910a2213c007812b025221744148905110e001430186f10786030412193670c161b241bf889d113e027c43f801f21f60e3418982f0801b000c81c802b224a) (q (ReplayFast.packedGroup 4 0x3be48f48011188a003c00288e280030254a0f8007012a01f49d3845d0006002417186e30232340c6228117019e03c4353875105961ccc000400f80fa545c41f400d800601c2004c095274e340c07f8007022e01140064007812a000c2548079012a001c05880f500fa567402f90d32a2e28440018009000e025403e93a706f6052c05880f52b3a017c869868f0006053c57e941f284a1a9c1e391f4800f000c04a8119000e1e5c0a88067028612a2003c15101ba03ec08440038006003c1b78003012a01f40588141000e058c074400f800601f4017801b0232001c2a78066800f0244001c095023201f40018075030a03fc345843f0202003c03d837d06ee04dc0038b432612004ca458c2f081204ba009cd030139003e3db8637002e1392001c07d022e5674a8b8a11012a4e9c007941f0d1e19dc2cb8ef9019e031c06694a71a0600dc00c837d06ee004c00a8a2317d201840328002803300dc34786771df2567407d80c90cd61c2c3fe82d9027e00a42a784a2801f00dc00c800f01320df200cc07d2a2e0254330818305b2507c77c85d50bb21f349d1854b0d620df2008cd03004200ec02b80110a2a32ca008c02100ae00ec00885990b5e071c105809500fa2ebc6818a4b038e2dec00f8249005600642a18b890d2e43aca0b8bd28043) (ReplayFast.packedGroup 1 0xe800d00fa00040038003012a046468193a708ba019c08b941f0952155406781430262002c17180f10dc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41655 : (runProg 6 (evenMask 217) (s41655,get4 s41655 0) p41655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h38 h44 h81 h82 h86 h88 h90 h100 h102 h104 h105 h108 h114 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u41 := (R u105 Z2083 105)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s41655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R Z7009 u104 104),(R u1 Z3 1)⟩,⟨Z718,Z4888,Z718,Z718⟩,⟨Z1494,Z5499,Z1494,Z1494⟩,⟨(R u49 Z2510 49),(R Z6204 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3578,(R (R Z7203 u82 82) u88 88),(R u100 Z174 100)⟩,⟨Z935,Z5005,Z935,Z935⟩,⟨(R Z1786 u36 36),Z5739,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),Z6414,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z366,Z3799,Z7423,Z366⟩,⟨(R u86 Z1110 86),Z5140,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u38 Z2033 38),Z5874,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u90 Z3001 90),(R Z6603 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4762,(R Z7670 u104 104),(R u79 Z550 79)⟩,⟨Z1343,Z5267,Z1343,Z1343⟩,⟨Z2295,(R Z6074 u104 104),Z2295,Z2295⟩,⟨(R Z3199 u54 54),Z6818,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨Z35,Z3399,(R Z7052 u82 82),Z35⟩,⟨(R u79 Z743 79),Z4904,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1529,Z5606,Z1529,Z1529⟩,⟨(R u49 Z2550 49),Z6246,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3619,(R Z7235 u82 82),(R u1 Z201 1)⟩,⟨(R Z969 u81 81),Z5039,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5819,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u127 Z2840 127),Z6456,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3860,(R Z7502 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1177 u88 88),Z5174,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u105 Z2121 105),Z5966,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨(R u127 Z3062 127),(R Z6652 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z599,Z4800,Z7729,Z599⟩,⟨Z1389,Z5300,Z1389,Z1389⟩,⟨(R u38 Z2353 38),Z6110,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3233 63),Z6880,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,Z7108,(R u65 Z70 65)⟩,⟨(R u15 Z760 15),Z4926,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u90 Z1545 90),Z5658,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2634 113),Z6307,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3675,(R Z7287 u82 82),(R u38 Z262 38)⟩,⟨Z985,Z5058,Z985,Z985⟩,⟨(R (R Z1918 u97 97) u102 102),Z5835,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u118 Z2886 118),Z6522,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3884,(R Z7530 u88 88),(R u105 (R u65 Z450 65) 105)⟩,⟨(R Z1208 u22 22),Z5192,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2153,Z6000,Z2153,Z2153⟩,⟨Z3106,(R Z6731 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z645 79),Z4834,Z7816,(R u79 Z645 79)⟩,⟨(R Z1416 u26 26),Z5436,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2378,Z6136,Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z6920,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R Z7157 u104 104),(R u65 Z128 65)⟩,⟨(R u79 Z792 79),Z4962,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1629,Z5706,Z1629,Z1629⟩,⟨(R u100 Z2683 100),(R Z6370 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3737,(R Z7346 u104 104),(R u79 Z328 79)⟩,⟨(R Z1021 u88 88),Z5096,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1946 38),Z5855,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2965,Z6567,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z497 90),Z4739,Z7633,(R u90 Z497 90)⟩,⟨(R u90 Z1315 90),Z5245,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u105 Z2229 105),Z6038,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R u63 Z3140 63),(R Z6761 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,Z4855,Z692,Z692⟩,⟨(R u90 Z1436 90),Z5460,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z6974,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3326,(R Z7018 u104 104),(R u1 Z7 1)⟩,⟨Z722,Z4892,Z722,Z722⟩,⟨Z1499,Z5505,Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R Z6218 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z178,Z3589,(R (R Z7207 u82 82) u88 88),Z178⟩,⟨Z948,Z5009,Z948,Z948⟩,⟨(R u100 Z1796 100),Z5743,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6420,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨Z373,Z3827,Z7445,Z373⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5144,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2040,Z5891,Z2040,Z2040⟩,⟨(R u90 Z3010 90),Z6616,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4769,(R Z7690 u104 104),(R u79 Z557 79)⟩,⟨Z1364,Z5288,Z1364,Z1364⟩,⟨Z2319,Z6087,Z2319,Z2319⟩,⟨(R Z3203 u54 54),Z6829,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,(R Z7068 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z747 79),Z4910,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1533 90),Z5630,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2596 49),Z6255,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R Z7244 u82 82),(R u65 Z225 65)⟩,⟨Z973,Z5043,Z973,Z973⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5823,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u127 Z2849 127),Z6478,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R Z7511 u88 88),(R u1 Z408 1)⟩,⟨Z1188,Z5178,Z1188,Z1188⟩,⟨(R u105 (R Z2130 u97 97) 105),Z5978,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨Z3073,Z6700,Z3073,Z3073⟩⟩,⟨⟨Z608,Z4806,Z7745,Z608⟩,⟨Z1394,Z5304,Z1394,Z1394⟩,⟨Z2358,Z6118,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6889,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,Z7115,(R u1 Z90 1)⟩,⟨(R u15 Z764 15),Z4932,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5662,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6318,Z2647,Z2647⟩⟩,⟨⟨(R u86 Z281 86),Z3682,(R Z7308 u88 88),(R u86 Z281 86)⟩,⟨Z989,Z5066,Z989,Z989⟩,⟨(R Z1923 u97 97),Z5839,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2914 49),Z6539,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z480 u26 26),Z4003,(R Z7543 u88 88),(R Z480 u26 26)⟩,⟨(R Z1257 u26 26),Z5215,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u105 Z2167 105),Z6014,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3115,Z6737,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),Z4838,Z7850,(R u79 Z656 79)⟩,⟨(R u90 Z1422 90),Z5441,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2386,(R Z6142 u104 104),Z2386,Z2386⟩,⟨(R u127 Z3258 127),Z6936,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z141,Z3536,(R (R Z7174 u82 82) u88 88),Z141⟩,⟨(R u49 (R u1 Z821 1) 49),Z4980,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1654 u88 88),Z5727,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2693 100),(R (R Z6375 u88 88) u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,Z7361,(R u79 Z340 79)⟩,⟨(R Z1044 u22 22),Z5100,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1981,Z5859,Z1981,Z1981⟩,⟨Z2982,Z6572,Z2982,Z2982⟩⟩,⟨⟨(R u90 Z502 90),Z4745,Z7639,(R u90 Z502 90)⟩,⟨(R u90 Z1321 90),Z5252,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2245 44),Z6050,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3154 127),Z6775,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z696,Z4876,Z696,Z696⟩,⟨Z1445,Z5481,Z1445,Z1445⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6183 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z6981,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z7035,(R u1 Z18 1)⟩,⟨(R u15 Z730 15),Z4896,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1510,Z5587,Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z6230 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3596,(R (R Z7214 u82 82) u88 88),(R u100 Z183 100)⟩,⟨Z952,Z5030,Z952,Z952⟩,⟨(R u100 Z1800 100),Z5747,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2806,Z6436,Z2806,Z2806⟩⟩,⟨⟨Z377,Z3831,Z7483,Z377⟩,⟨Z1136,Z5165,Z1136,Z1136⟩,⟨Z2050,Z5954,Z2050,Z2050⟩,⟨(R u63 Z3037 63),Z6627,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u44 Z578 44),Z4776,(R Z7705 u104 104),(R u44 Z578 44)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨Z2330,Z6098,Z2330,Z2330⟩,⟨Z3215,Z6840,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,Z7081,(R u1 Z43 1)⟩,⟨(R u79 Z751 79),Z4916,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5639,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2608 49),Z6264,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R Z7254 u82 82),(R u65 Z233 65)⟩,⟨Z977,Z5049,Z977,Z977⟩,⟨(R u38 Z1874 38),Z5827,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2859,Z6492,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z423 1),Z3875,(R (R Z7515 u88 88) u104 104),(R u1 Z423 1)⟩,⟨Z1192,Z5182,Z1192,Z1192⟩,⟨(R u105 (R Z2135 u97 97) 105),Z5986,(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨(R u44 Z3085 44),(R Z6714 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z615 u108 108),Z4810,(R Z7753 u104 104),(R Z615 u108 108)⟩,⟨Z1402,Z5308,Z1402,Z1402⟩,⟨(R u38 Z2363 38),Z6124,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3244 63),(R Z6901 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,Z7127,(R u1 Z102 1)⟩,⟨(R u15 Z768 15),Z4936,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5690,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,(R Z6352 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u86 Z290 86),Z3691,(R Z7316 u88 88),(R u86 Z290 86)⟩,⟨Z1004,Z5070,Z1004,Z1004⟩,⟨(R u38 Z1929 38),Z5843,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2943 113),(R Z6544 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4527,(R (R Z7551 u88 88) u104 104),(R Z485 u26 26)⟩,⟨(R u90 Z1264 90),Z5220,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u105 Z2171 105),Z6026,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R Z3121 u108 108),(R Z6748 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4845,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1428,Z5447,Z1428,Z1428⟩,⟨(R Z2395 u102 102),Z6155,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3263 127),(R Z6949 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z162,Z3553,(R (R Z7181 u82 82) u104 104),Z162⟩,⟨(R (R Z885 u22 22) u26 26),Z4989,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5731,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2718 49),(R Z6388 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R Z7379 u104 104),(R u79 Z346 79)⟩,⟨Z1049,Z5124,Z1049,Z1049⟩,⟨Z2016,Z5863,Z2016,Z2016⟩,⟨(R Z2989 u26 26),Z6586,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z512,Z4749,(R Z7645 u104 104),Z512⟩,⟨(R u90 Z1330 90),Z5257,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2252 44),Z6062,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3165 127),Z6789,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z707,Z4880,Z707,Z707⟩,⟨Z1455,Z5485,Z1455,Z1455⟩,⟨Z2478,(R Z6191 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3295 127),(R Z6985 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R Z7044 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z738 15),Z4900,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5600,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),(R Z6238 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3614,(R Z7229 u82 82),(R u100 Z187 100)⟩,⟨(R Z964 u81 81),Z5034,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u100 Z1847 100),Z5751,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2815 63),Z6450,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z390,Z3847,(R Z7493 u88 88),Z390⟩,⟨Z1155,Z5169,Z1155,Z1155⟩,⟨(R u105 Z2113 105),Z5960,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u127 Z3051 127),(R Z6640 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4780,(R Z7714 u104 104),(R u44 Z585 44)⟩,⟨Z1381,Z5296,Z1381,Z1381⟩,⟨Z2348,(R Z6103 u82 82),Z2348,Z2348⟩,⟨Z3222,(R Z6865 u104 104),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R (R Z7088 u88 88) u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z755 79),Z4920,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u86 Z1541 86),Z5651,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2623 113),Z6280,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z244,Z3661,(R Z7271 u82 82),Z244⟩,⟨Z981,Z5053,Z981,Z981⟩,⟨Z1911,Z5831,Z1911,Z1911⟩,⟨(R Z2882 u54 54),Z6500,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z3879,(R Z7523 u88 88),(R u105 (R u65 Z441 65) 105)⟩,⟨Z1202,Z5188,Z1202,Z1202⟩,⟨(R u44 Z2149 44),Z5994,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3091 44),Z6720,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4827,(R Z7778 u104 104),(R u15 Z619 15)⟩,⟨Z1412,Z5312,Z1412,Z1412⟩,⟨Z2367,Z6131,Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z6909 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z7136,(R u65 Z117 65)⟩,⟨(R u79 Z788 79),Z4958,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1617,Z5699,Z1617,Z1617⟩,⟨(R Z2673 u36 36),(R Z6363 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3729,Z7333,(R u15 Z309 15)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5090,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1937 38),Z5850,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2953 113),Z6558,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4733,Z7568,(R u90 Z491 90)⟩,⟨(R u90 Z1271 90),Z5239,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2181,Z6031,Z2181,Z2181⟩,⟨(R u63 Z3126 63),(R Z6753 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z688,Z4851,Z688,Z688⟩,⟨(R u90 Z1432 90),Z5453,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2400 u102 102),Z6167,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3267 63),(R Z6956 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3561,(R Z7190 u82 82),(R Z166 u36 36)⟩,⟨(R (R Z889 u22 22) u26 26),Z4999,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1736 u36 36),Z5735,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6400 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z356,Z3767,(R Z7401 u88 88),Z356⟩,⟨(R u86 Z1057 86),Z5134,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2027 u104 104),Z5869,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2994,Z6598,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z539 79),Z4756,(R Z7660 u104 104),(R u79 Z539 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5263,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2261 44),Z6068,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3183,(R (R Z6799 u88 88) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z712,Z4884,Z712,Z712⟩,⟨Z1471,Z5492,Z1471,Z1471⟩,⟨(R Z2503 u108 108),(R Z6198 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3299 127),(R Z6994 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,Z7012,(R u1 Z4 1)⟩,⟨Z719,Z4889,Z719,Z719⟩,⟨Z1495,Z5502,Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z175,Z3579,(R (R Z7204 u82 82) u88 88),Z175⟩,⟨Z939,Z5006,Z939,Z939⟩,⟨(R Z1787 u36 36),Z5740,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),Z6415,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z367,Z3800,Z7424,Z367⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5141,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u38 Z2034 38),Z5879,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3003,(R Z6604 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z551 79),Z4764,(R Z7672 u104 104),(R u79 Z551 79)⟩,⟨Z1345,Z5285,Z1345,Z1345⟩,⟨(R Z2316 u41 41),(R Z6075 u104 104),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3200,Z6819,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R Z7054 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z744 79),Z4906,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1530,Z5607,Z1530,Z1530⟩,⟨(R u49 Z2551 49),Z6248,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R Z7237 u82 82),(R u1 Z206 1)⟩,⟨Z970,Z5040,Z970,Z970⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5820,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u127 Z2841 127),Z6458,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3861,(R Z7504 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1179 u88 88),Z5175,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u105 Z2122 105),Z5968,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u127 Z3063 127),Z6690,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z602,Z4801,Z7731,Z602⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨Z2355,Z6112,Z2355,Z2355⟩,⟨(R u63 Z3234 63),Z6882,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3464,Z7110,(R Z87 u82 82)⟩,⟨(R u15 Z761 15),Z4929,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u86 Z1546 86),Z5659,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2635 113),Z6310,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3677,(R Z7289 u82 82),(R Z268 u22 22)⟩,⟨Z986,Z5060,Z986,Z986⟩,⟨(R (R Z1919 u97 97) u102 102),Z5836,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u118 Z2896 118),Z6534,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u105 (R u65 Z452 65) 105),Z3885,(R (R Z7532 u88 88) u104 104),(R u105 (R u65 Z452 65) 105)⟩,⟨Z1235,Z5209,Z1235,Z1235⟩,⟨Z2154,(R Z6002 u104 104),Z2154,Z2154⟩,⟨Z3108,Z6733,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),Z4835,(R Z7827 u104 104),(R u79 Z646 79)⟩,⟨(R Z1418 u26 26),Z5437,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2380,Z6138,Z2380,Z2380⟩,⟨(R u127 Z3255 127),Z6922,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3522,Z7167,(R u65 Z129 65)⟩,⟨(R u79 Z793 79),Z4963,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1630,Z5707,Z1630,Z1630⟩,⟨(R u100 Z2690 100),(R Z6372 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,Z7354,(R u79 Z331 79)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5097,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5856,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨Z2968,Z6568,Z2968,Z2968⟩⟩,⟨⟨(R u90 Z499 90),Z4740,Z7634,(R u90 Z499 90)⟩,⟨(R u90 Z1317 90),Z5246,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u105 Z2230 105),Z6040,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u127 Z3151 127),(R Z6765 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,Z4856,Z693,Z693⟩,⟨Z1437,Z5461,Z1437,Z1437⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6175 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6975 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R Z7019 u104 104),(R u1 Z8 1)⟩,⟨Z723,Z4893,Z723,Z723⟩,⟨Z1500,Z5506,Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R Z6219 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z179,Z3591,(R (R (R Z7208 u82 82) u88 88) u104 104),Z179⟩,⟨Z949,Z5010,Z949,Z949⟩,⟨(R u100 Z1797 100),Z5744,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6424 u104 104),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨Z374,Z3828,Z7450,Z374⟩,⟨Z1129,Z5145,Z1129,Z1129⟩,⟨(R u38 Z2044 38),Z5915,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3012 u114 114),Z6618,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z562,Z4771,Z7693,Z562⟩,⟨Z1366,Z5289,Z1366,Z1366⟩,⟨(R u105 Z2326 105),Z6088,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u118 Z3208 118),(R Z6832 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3420,Z7073,(R u1 Z40 1)⟩,⟨(R u79 Z748 79),Z4913,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u86 Z1534 86),Z5635,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2597 49),Z6256,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R Z7245 u82 82),(R u65 Z226 65)⟩,⟨Z974,Z5044,Z974,Z974⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5824,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u127 Z2850 127),Z6479,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R Z7512 u88 88),(R u1 Z411 1)⟩,⟨Z1189,Z5179,Z1189,Z1189⟩,⟨(R u105 (R Z2131 u97 97) 105),Z5980,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u44 Z3079 44),Z6706,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z612,Z4807,Z7747,Z612⟩,⟨Z1399,Z5305,Z1399,Z1399⟩,⟨(R u38 Z2359 38),Z6120,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3238 63),Z6893,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z7117,(R u1 Z91 1)⟩,⟨(R u15 Z765 15),Z4933,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5683,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2662,(R Z6323 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z284,Z3684,(R Z7309 u88 88),Z284⟩,⟨Z990,Z5067,Z990,Z990⟩,⟨(R u38 Z1925 38),Z5840,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2921 49),Z6540,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u26 26),Z4051,(R Z7545 u88 88),(R Z482 u26 26)⟩,⟨(R Z1259 u26 26),Z5216,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u105 Z2168 105),Z6015,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨(R Z3118 u108 108),(R Z6741 u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4841,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1423 90),Z5442,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2387,(R Z6143 u104 104),Z2387,Z2387⟩,⟨(R u127 Z3259 127),(R Z6946 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z146,Z3542,(R Z7176 u82 82),Z146⟩,⟨(R u49 (R u1 Z827 1) 49),Z4984,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1655,Z5728,Z1655,Z1655⟩,⟨(R Z2695 u114 114),(R (R Z6376 u88 88) u104 104),(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,(R Z7363 u104 104),(R u79 Z341 79)⟩,⟨(R Z1045 u22 22),Z5101,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2001,Z5860,Z2001,Z2001⟩,⟨Z2986,(R Z6574 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z504 90),Z4746,Z7640,(R u90 Z504 90)⟩,⟨(R u90 Z1324 90),Z5254,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2246 44),Z6051,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3162 127),Z6776,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,Z4877,Z697,Z697⟩,⟨Z1447,Z5482,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),Z6982,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R Z7038 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z4897,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1516,Z5591,Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z6232 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z184,Z3602,(R Z7224 u82 82),Z184⟩,⟨Z960,Z5031,Z960,Z960⟩,⟨(R u100 Z1801 100),Z5748,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2808 63),Z6438,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z378,Z3832,Z7485,Z378⟩,⟨Z1141,Z5166,Z1141,Z1141⟩,⟨(R Z2055 u36 36),Z5955,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3045 127),Z6628,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,Z4777,Z7708,Z579⟩,⟨Z1371,Z5293,Z1371,Z1371⟩,⟨(R u105 Z2338 105),Z6099,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R u118 Z3217 118),(R Z6841 u104 104),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R Z7083 u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z752 79),Z4917,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u90 Z1538 90),Z5643,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),(R Z6266 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3647,(R Z7256 u82 82),(R u65 Z237 65)⟩,⟨Z978,Z5050,Z978,Z978⟩,⟨(R u38 Z1879 38),Z5828,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2878,Z6494,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R Z7518 u88 88),(R u65 Z434 65)⟩,⟨Z1199,Z5183,Z1199,Z1199⟩,⟨Z2136,Z5990,Z2136,Z2136⟩,⟨Z3086,Z6716,Z3086,Z3086⟩⟩,⟨⟨(R Z616 u108 108),Z4811,Z7763,(R Z616 u108 108)⟩,⟨Z1403,Z5309,Z1403,Z1403⟩,⟨Z2364,Z6126,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R Z7130 u104 104),(R u1 Z104 1)⟩,⟨(R u79 Z785 79),Z4953,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5691,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6354 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z295 u102 102),Z3725,(R Z7317 u88 88),(R Z295 u102 102)⟩,⟨Z1005,Z5071,Z1005,Z1005⟩,⟨(R u38 Z1931 38),Z5847,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 (R u105 Z2946 105) 113),Z6554,(R u113 (R u105 Z2946 105) 113),(R u113 (R u105 Z2946 105) 113)⟩⟩,⟨⟨Z486,Z4549,(R Z7561 u88 88),Z486⟩,⟨(R u90 Z1265 90),Z5221,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u105 Z2172 105),Z6027,(R u105 Z2172 105),(R u105 Z2172 105)⟩,⟨(R Z3122 u108 108),(R Z6749 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z669,Z4846,Z669,Z669⟩,⟨Z1429,Z5448,Z1429,Z1429⟩,⟨(R Z2396 u102 102),Z6156,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3264,(R Z6951 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3555,(R Z7184 u82 82),(R Z163 u36 36)⟩,⟨(R (R Z886 u22 22) u26 26),Z4991,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5732,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6390 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z349,Z3763,(R Z7380 u104 104),Z349⟩,⟨(R u86 Z1051 86),Z5125,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,Z5864,Z2022,Z2022⟩,⟨(R Z2990 u26 26),Z6587,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4750,Z7648,(R u15 Z518 15)⟩,⟨(R u90 Z1333 90),Z5260,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2254 44),Z6063,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3166 127),(R Z6794 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,Z4881,Z708,Z708⟩,⟨Z1456,Z5486,Z1456,Z1456⟩,⟨Z2496,(R Z6194 u82 82),Z2496,Z2496⟩,⟨(R u127 Z3296 127),Z6989,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R (R Z7046 u82 82) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z739 15),Z4901,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5601,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),(R Z6240 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z188,Z3615,(R Z7230 u82 82),Z188⟩,⟨(R Z965 u81 81),Z5035,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u100 Z1848 100),Z5752,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),Z6453,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3848,(R (R Z7494 u88 88) u104 104),(R Z400 u88 88)⟩,⟨Z1167,Z5170,Z1167,Z1167⟩,⟨(R u105 Z2115 105),(R Z5962 u82 82),(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨(R u127 Z3056 127),(R Z6642 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z586,Z4781,(R Z7715 u104 104),Z586⟩,⟨Z1382,Z5297,Z1382,Z1382⟩,⟨(R u38 Z2350 38),(R Z6104 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u118 Z3223 118),(R Z6866 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R Z7091 u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z757 79),Z4922,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1542,Z5655,Z1542,Z1542⟩,⟨(R u113 Z2624 113),Z6282,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3670,(R (R Z7274 u82 82) u104 104),Z247⟩,⟨Z982,Z5054,Z982,Z982⟩,⟨Z1912,Z5832,Z1912,Z1912⟩,⟨(R Z2883 u54 54),Z6503,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R (R Z7524 u88 88) u104 104),(R u65 Z446 65)⟩,⟨(R Z1203 u22 22),Z5189,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2150 44),Z5996,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3093,Z6721,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z621 15),Z4830,(R Z7781 u104 104),(R u15 Z621 15)⟩,⟨Z1413,Z5431,Z1413,Z1413⟩,⟨(R u38 Z2368 38),Z6132,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3251 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,Z7144,(R u65 Z118 65)⟩,⟨(R u79 Z789 79),Z4959,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1621,Z5703,Z1621,Z1621⟩,⟨Z2678,(R Z6364 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u15 Z314 15),Z3732,Z7335,(R u15 Z314 15)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5091,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1939 38),Z5851,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 (R u105 Z2955 105) 113),Z6559,(R u113 (R u105 Z2955 105) 113),(R u113 (R u105 Z2955 105) 113)⟩⟩,⟨⟨Z492,Z4734,(R Z7571 u104 104),Z492⟩,⟨Z1277,Z5240,Z1277,Z1277⟩,⟨Z2182,Z6032,Z2182,Z2182⟩,⟨(R u63 Z3127 63),(R Z6754 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,Z4852,Z689,Z689⟩,⟨(R u90 Z1433 90),Z5456,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R Z6958 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3572,(R Z7199 u82 82),(R Z167 u36 36)⟩,⟨Z917,Z5000,Z917,Z917⟩,⟨(R u100 Z1753 100),Z5736,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6404,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z359,Z3774,(R (R Z7404 u88 88) u104 104),Z359⟩,⟨(R u86 Z1058 86),Z5135,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2028 u104 104),Z5870,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z2995 90),Z6599,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4757,Z7663,(R u79 Z543 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5264,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6070,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3189,(R Z6802 u88 88),Z3189,Z3189⟩⟩,⟨⟨Z714,Z4885,Z714,Z714⟩,⟨Z1478,Z5495,Z1478,Z1478⟩,⟨(R Z2504 u104 104),(R Z6200 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3300 127),Z6997,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,Z7013,(R u1 Z5 1)⟩,⟨Z720,Z4890,Z720,Z720⟩,⟨Z1496,Z5503,Z1496,Z1496⟩,⟨(R u49 Z2512 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3582,(R (R Z7205 u82 82) u88 88),(R u100 Z176 100)⟩,⟨Z940,Z5007,Z940,Z940⟩,⟨(R Z1788 u36 36),Z5741,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z6416,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z369,Z3823,(R Z7427 u104 104),Z369⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5142,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2038,Z5883,Z2038,Z2038⟩,⟨(R u90 Z3004 90),Z6614,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4766,Z7682,(R u79 Z555 79)⟩,⟨Z1355,Z5286,Z1355,Z1355⟩,⟨(R Z2317 u41 41),(R Z6076 u104 104),(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨(R Z3201 u54 54),(R Z6822 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R Z7061 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z745 79),Z4908,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5627,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2594,Z6250,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3632,(R Z7240 u82 82),(R u1 Z213 1)⟩,⟨Z971,Z5041,Z971,Z971⟩,⟨(R (R u100 Z1867 100) u104 104),Z5821,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2846 127),Z6460,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3862,(R (R Z7505 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1180 u88 88),Z5176,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u105 Z2125 105),Z5970,(R u105 Z2125 105),(R u105 Z2125 105)⟩,⟨Z3068,Z6692,Z3068,Z3068⟩⟩,⟨⟨Z603,Z4802,(R Z7741 u104 104),Z603⟩,⟨Z1392,Z5302,Z1392,Z1392⟩,⟨(R u38 Z2356 38),(R Z6114 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3235 63),(R Z6884 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z88,Z3465,(R Z7111 u104 104),Z88⟩,⟨(R u15 Z762 15),Z4930,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1553,Z5660,Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6314,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z3679,(R Z7291 u82 82),Z275⟩,⟨Z987,Z5061,Z987,Z987⟩,⟨(R (R Z1920 u97 97) u102 102),Z5837,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6536,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z3886,(R (R Z7539 u88 88) u104 104),Z459⟩,⟨Z1248,Z5210,Z1248,Z1248⟩,⟨Z2155,(R Z6003 u104 104),Z2155,Z2155⟩,⟨Z3110,(R Z6734 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z647 79),Z4836,(R Z7829 u104 104),(R u79 Z647 79)⟩,⟨(R Z1420 u26 26),Z5439,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2381,Z6139,Z2381,Z2381⟩,⟨(R u127 Z3256 127),(R Z6925 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,Z7169,(R u65 Z130 65)⟩,⟨(R u79 Z794 79),Z4964,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1631,Z5725,Z1631,Z1631⟩,⟨Z2691,(R (R Z6373 u88 88) u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z334 79),Z3741,(R Z7355 u104 104),(R u79 Z334 79)⟩,⟨Z1023,Z5098,Z1023,Z1023⟩,⟨Z1977,Z5857,Z1977,Z1977⟩,⟨Z2976,Z6570,Z2976,Z2976⟩⟩,⟨⟨Z500,Z4743,Z7635,Z500⟩,⟨(R u90 Z1318 90),Z5247,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2240 u108 108),Z6042,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),Z6767,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,Z4857,Z694,Z694⟩,⟨Z1439,Z5462,Z1439,Z1439⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z6978,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3335,(R Z7021 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z726 15),Z4894,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1503,Z5507,Z1503,Z1503⟩,⟨(R u49 Z2521 49),(R Z6220 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3593,(R (R Z7211 u82 82) u88 88),(R u100 Z180 100)⟩,⟨Z950,Z5011,Z950,Z950⟩,⟨(R u100 Z1798 100),Z5745,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6434,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z375,Z3829,Z7452,Z375⟩,⟨Z1130,Z5146,Z1130,Z1130⟩,⟨(R u38 Z2045 38),Z5919,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3024 63),Z6619,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z565,Z4772,Z7694,Z565⟩,⟨Z1367,Z5290,Z1367,Z1367⟩,⟨(R u105 Z2327 105),Z6090,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R u118 Z3211 118),Z6835,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,Z7078,(R u1 Z41 1)⟩,⟨(R u79 Z749 79),Z4914,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u86 Z1535 86),Z5636,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2598 49),Z6260,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R Z7249 u82 82),(R u65 Z227 65)⟩,⟨Z975,Z5045,Z975,Z975⟩,⟨Z1871,Z5825,Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z6482,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R Z7513 u88 88),(R u1 Z414 1)⟩,⟨Z1190,Z5180,Z1190,Z1190⟩,⟨(R u105 (R Z2133 u97 97) 105),Z5982,(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨Z3082,Z6707,Z3082,Z3082⟩⟩,⟨⟨(R Z613 u108 108),Z4808,(R Z7750 u104 104),(R Z613 u108 108)⟩,⟨Z1400,Z5306,Z1400,Z1400⟩,⟨Z2361,Z6122,Z2361,Z2361⟩,⟨(R u63 Z3239 63),(R Z6894 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z7118,(R u1 Z92 1)⟩,⟨(R u15 Z766 15),Z4934,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5685,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,Z6338,Z2665,Z2665⟩⟩,⟨⟨(R u86 Z285 86),Z3686,(R Z7310 u88 88),(R u86 Z285 86)⟩,⟨Z992,Z5068,Z992,Z992⟩,⟨(R u38 Z1926 38),Z5841,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2930 49),(R Z6542 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4469,(R (R Z7548 u88 88) u104 104),(R Z483 u26 26)⟩,⟨(R Z1260 u26 26),Z5218,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u105 Z2169 105),Z6016,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3119,Z6744,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),Z4842,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1424 90),Z5443,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2390,(R Z6144 u104 104),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z6947 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z155,Z3546,(R Z7178 u82 82),Z155⟩,⟨(R u49 (R u1 Z830 1) 49),Z4987,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1656 u88 88),Z5729,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2700,(R Z6386 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R Z7370 u104 104),(R u79 Z343 79)⟩,⟨(R Z1046 u22 22),Z5116,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2002,Z5861,Z2002,Z2002⟩,⟨(R Z2987 u26 26),(R Z6575 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z505 90),Z4747,Z7642,(R u90 Z505 90)⟩,⟨(R u90 Z1326 90),Z5255,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2248 44),Z6054,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3163 127),Z6778,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,Z4878,Z702,Z702⟩,⟨Z1452,Z5483,Z1452,Z1452⟩,⟨Z2454,(R Z6186 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3293 127),Z6983,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R (R Z7039 u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z734 15),Z4898,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5595,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2534 113),Z6234,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3604,(R Z7227 u82 82),(R u100 Z185 100)⟩,⟨Z961,Z5032,Z961,Z961⟩,⟨Z1808,Z5749,Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z6446,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z379,Z3842,(R Z7491 u88 88),Z379⟩,⟨Z1153,Z5167,Z1153,Z1153⟩,⟨(R u105 Z2110 105),Z5958,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u127 Z3049 127),(R Z6638 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4778,Z7709,(R u44 Z580 44)⟩,⟨Z1375,Z5294,Z1375,Z1375⟩,⟨(R u105 Z2339 105),Z6100,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R u118 Z3220 118),Z6847,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R Z7084 u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z753 79),Z4918,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u90 Z1539 90),Z5648,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2621 113),(R Z6268 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3649,(R (R Z7265 u82 82) u104 104),(R u65 Z238 65)⟩,⟨Z979,Z5051,Z979,Z979⟩,⟨Z1885,Z5829,Z1885,Z1885⟩,⟨(R Z2880 u54 54),Z6495,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R Z7519 u88 88),(R u65 Z437 65)⟩,⟨Z1200,Z5186,Z1200,Z1200⟩,⟨(R u44 Z2147 44),Z5991,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3087 44),(R Z6717 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z617 u108 108),Z4812,Z7765,(R Z617 u108 108)⟩,⟨Z1404,Z5310,Z1404,Z1404⟩,⟨(R u38 Z2365 38),Z6127,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3248 127),(R Z6905 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,Z7133,(R u65 Z115 65)⟩,⟨(R u79 Z786 79),Z4954,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5692,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6358 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z300,Z3726,(R Z7319 u88 88),Z300⟩,⟨Z1006,Z5072,Z1006,Z1006⟩,⟨(R u38 Z1933 38),Z5848,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2947 113),Z6555,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4551,(R Z7563 u88 88),(R u90 Z488 90)⟩,⟨(R u90 Z1267 90),Z5235,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2179,Z6028,Z2179,Z2179⟩,⟨(R Z3123 u108 108),(R (R Z6750 u82 82) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z671,Z4847,Z671,Z671⟩,⟨Z1430,Z5450,Z1430,Z1430⟩,⟨(R Z2398 u102 102),Z6158,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3557,(R Z7185 u82 82),(R Z164 u36 36)⟩,⟨(R Z887 u22 22),Z4995,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5733,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6398 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z353,Z3764,Z7392,Z353⟩,⟨(R u86 Z1052 86),Z5127,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2024 u104 104),Z5865,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2991 u26 26),Z6588,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4751,Z7649,(R u15 Z519 15)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5261,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2255 44),Z6066,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3175,(R Z6795 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z710,Z4882,Z710,Z710⟩,⟨Z1464,Z5487,Z1464,Z1464⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6195 u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3297 127),Z6991,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R Z7049 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z741 15),Z4902,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1527 90),Z5604,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2545 49),Z6242,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3616,(R (R Z7231 u82 82) u104 104),Z194⟩,⟨(R Z966 u81 81),Z5036,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u100 Z1854 100),Z5817,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2834 127),Z6454,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3849,(R Z7497 u88 88),(R Z401 u104 104)⟩,⟨Z1168,Z5172,Z1168,Z1168⟩,⟨(R u105 Z2116 105),(R Z5963 u82 82),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u127 Z3057 127),(R Z6643 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z593,Z4782,(R Z7717 u104 104),Z593⟩,⟨Z1383,Z5298,Z1383,Z1383⟩,⟨Z2351,Z6106,Z2351,Z2351⟩,⟨Z3226,(R Z6868 u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R Z7094 u88 88),(R u65 Z66 65)⟩,⟨Z758,Z4924,Z758,Z758⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5656,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2632 113),Z6290,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3672,(R (R Z7275 u82 82) u104 104),(R u38 Z251 38)⟩,⟨Z983,Z5055,Z983,Z983⟩,⟨Z1913,Z5833,Z1913,Z1913⟩,⟨Z2884,Z6518,Z2884,Z2884⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3881,(R Z7527 u88 88),(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1204 u22 22),Z5190,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2151 44),Z5998,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3099,Z6723,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),Z4831,(R Z7799 u104 104),(R u15 Z622 15)⟩,⟨Z1414,Z5432,Z1414,Z1414⟩,⟨Z2375,Z6134,Z2375,Z2375⟩,⟨(R u127 Z3252 127),(R Z6914 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R Z7154 u104 104),(R u65 Z126 65)⟩,⟨(R u79 Z790 79),Z4960,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1627,Z5704,Z1627,Z1627⟩,⟨(R u100 Z2679 100),(R Z6366 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u15 Z317 15),Z3733,(R Z7336 u104 104),(R u15 Z317 15)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5094,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z1942 38),Z5853,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2956 113),Z6560,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4736,Z7594,(R u90 Z495 90)⟩,⟨Z1280,Z5243,Z1280,Z1280⟩,⟨(R Z2188 u108 108),(R Z6034 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,Z4853,Z690,Z690⟩,⟨(R u90 Z1434 90),Z5457,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z6971,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z172,Z3574,(R Z7201 u82 82),Z172⟩,⟨Z922,Z5001,Z922,Z922⟩,⟨(R (R (R Z1763 u97 97) u102 102) u114 114),Z5737,(R (R (R Z1763 u97 97) u102 102) u114 114),(R (R (R Z1763 u97 97) u102 102) u114 114)⟩,⟨(R u113 Z2738 113),Z6410,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z363,Z3793,Z7413,Z363⟩,⟨Z1063,Z5136,Z1063,Z1063⟩,⟨Z2029,Z5871,Z2029,Z2029⟩,⟨Z2997,Z6600,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z544 79),Z4760,Z7664,(R u79 Z544 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5265,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6071,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3196,(R Z6803 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z715,Z4886,Z715,Z715⟩,⟨Z1490,Z5496,Z1490,Z1490⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6202 u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3316,Z6998,Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z7015,(R u1 Z6 1)⟩,⟨Z721,Z4891,Z721,Z721⟩,⟨Z1497,Z5504,Z1497,Z1497⟩,⟨(R u49 Z2514 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3585,(R (R Z7206 u82 82) u88 88),(R u100 Z177 100)⟩,⟨Z941,Z5008,Z941,Z941⟩,⟨(R Z1789 u36 36),Z5742,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 Z2781 118),Z6418,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z372,Z3826,(R Z7437 u104 104),Z372⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5143,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2039,(R Z5887 u82 82),Z2039,Z2039⟩,⟨(R u90 Z3007 90),Z6615,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4767,Z7689,(R u79 Z556 79)⟩,⟨Z1362,Z5287,Z1362,Z1362⟩,⟨(R Z2318 u41 41),Z6086,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R Z3202 u54 54),Z6826,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7067,(R u1 Z38 1)⟩,⟨(R u79 Z746 79),Z4909,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u90 Z1532 90),Z5628,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2595 49),Z6254,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R (R Z7241 u82 82) u104 104),(R u65 Z221 65)⟩,⟨Z972,Z5042,Z972,Z972⟩,⟨(R (R u100 Z1868 100) u108 108),Z5822,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u127 Z2847 127),(R Z6466 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z3864,(R Z7509 u88 88),Z406⟩,⟨Z1187,Z5177,Z1187,Z1187⟩,⟨(R u105 Z2128 105),(R Z5974 u88 88),(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3071,Z6699,Z3071,Z3071⟩⟩,⟨⟨Z605,Z4805,Z7744,Z605⟩,⟨Z1393,Z5303,Z1393,Z1393⟩,⟨(R u38 Z2357 38),(R Z6116 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3236 63),(R Z6887 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,Z7114,(R u1 Z89 1)⟩,⟨(R u15 Z763 15),Z4931,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5661,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6316,Z2645,Z2645⟩⟩,⟨⟨(R u86 Z276 86),Z3680,(R Z7307 u88 88),(R u86 Z276 86)⟩,⟨Z988,Z5062,Z988,Z988⟩,⟨(R (R Z1922 u97 97) u102 102),Z5838,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2912,Z6538,Z2912,Z2912⟩⟩,⟨⟨Z472,Z4001,(R Z7542 u88 88),Z472⟩,⟨(R Z1256 u26 26),Z5211,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2156,(R Z6004 u104 104),Z2156,Z2156⟩,⟨Z3112,Z6736,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),Z4837,(R Z7831 u104 104),(R u79 Z648 79)⟩,⟨(R u90 Z1421 90),Z5440,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2384,Z6140,Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z6929,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z139,Z3525,Z7171,Z139⟩,⟨Z810,Z4965,Z810,Z810⟩,⟨(R Z1653 u88 88),Z5726,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2692 100),(R (R Z6374 u88 88) u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,Z7359,(R u79 Z335 79)⟩,⟨Z1037,Z5099,Z1037,Z1037⟩,⟨Z1978,Z5858,Z1978,Z1978⟩,⟨Z2977,Z6571,Z2977,Z2977⟩⟩,⟨⟨(R u90 Z501 90),Z4744,(R Z7636 u104 104),(R u90 Z501 90)⟩,⟨(R u90 Z1320 90),Z5251,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2243 44),(R Z6046 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3153 127),(R Z6772 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4858,Z695,Z695⟩,⟨Z1440,Z5463,Z1440,Z1440⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),Z6979,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7031,(R u1 Z12 1)⟩,⟨(R u15 Z728 15),Z4895,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1504,Z5508,Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R Z6222 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3595,(R (R Z7212 u82 82) u88 88),(R u100 Z182 100)⟩,⟨Z951,Z5029,Z951,Z951⟩,⟨(R u100 Z1799 100),Z5746,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6435,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨Z376,Z3830,(R Z7470 u104 104),Z376⟩,⟨Z1132,Z5147,Z1132,Z1132⟩,⟨(R u38 Z2046 38),Z5943,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3025 63),Z6620,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4773,Z7696,(R u44 Z569 44)⟩,⟨Z1369,Z5291,Z1369,Z1369⟩,⟨(R u105 Z2328 105),Z6092,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R u118 Z3214 118),Z6836,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,Z7079,(R u1 Z42 1)⟩,⟨(R u79 Z750 79),Z4915,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1536,Z5637,Z1536,Z1536⟩,⟨(R u49 Z2606 49),Z6262,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R (R Z7250 u82 82) u104 104),(R u65 Z232 65)⟩,⟨Z976,Z5047,Z976,Z976⟩,⟨(R u38 Z1873 38),Z5826,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2855,Z6490,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z420 1),Z3874,(R Z7514 u88 88),(R u1 Z420 1)⟩,⟨Z1191,Z5181,Z1191,Z1191⟩,⟨(R u105 (R Z2134 u97 97) 105),Z5984,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨(R u44 Z3083 44),Z6713,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R Z614 u108 108),Z4809,(R Z7751 u104 104),(R Z614 u108 108)⟩,⟨Z1401,Z5307,Z1401,Z1401⟩,⟨(R u38 Z2362 38),Z6123,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3242 63),Z6900,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R Z7121 u104 104),(R u1 Z100 1)⟩,⟨(R u15 Z767 15),Z4935,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5689,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6350 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u86 Z287 86),Z3688,(R (R Z7313 u88 88) u104 104),(R u86 Z287 86)⟩,⟨Z996,Z5069,Z996,Z996⟩,⟨(R u38 Z1928 38),Z5842,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2940 113),(R Z6543 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4471,(R (R Z7549 u88 88) u104 104),(R Z484 u26 26)⟩,⟨(R u90 Z1262 90),Z5219,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u105 Z2170 105),Z6018,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R Z3120 u108 108),Z6747,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4843,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1427,Z5446,Z1427,Z1427⟩,⟨Z2393,Z6154,Z2393,Z2393⟩,⟨(R u127 Z3261 127),(R Z6948 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z158,Z3547,(R Z7180 u82 82),Z158⟩,⟨(R u49 (R u1 Z831 1) 49),Z4988,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1657 u88 88),Z5730,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2713 49),(R Z6387 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,Z7374,(R u79 Z344 79)⟩,⟨(R Z1048 u22 22),Z5120,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2015,Z5862,Z2015,Z2015⟩,⟨(R Z2988 u26 26),(R Z6576 u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z507,Z4748,Z7644,Z507⟩,⟨(R u90 Z1327 90),Z5256,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2249 44),Z6059,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3164 127),(R Z6779 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z706,Z4879,Z706,Z706⟩,⟨Z1454,Z5484,Z1454,Z1454⟩,⟨(R u44 Z2465 44),(R Z6190 u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3294 127),Z6984,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7042 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z737 15),Z4899,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5596,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z6236,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨(R u100 Z186 100),Z3613,(R Z7228 u82 82),(R u100 Z186 100)⟩,⟨Z963,Z5033,Z963,Z963⟩,⟨(R Z1817 u97 97),Z5750,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z2814 63),Z6448,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3843,(R Z7492 u88 88),Z380⟩,⟨Z1154,Z5168,Z1154,Z1154⟩,⟨(R u105 Z2112 105),Z5959,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨(R u127 Z3050 127),(R Z6639 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4779,Z7711,(R u44 Z581 44)⟩,⟨Z1376,Z5295,Z1376,Z1376⟩,⟨Z2345,(R Z6102 u82 82),Z2345,Z2345⟩,⟨(R u118 Z3221 118),Z6859,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R Z7085 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z754 79),Z4919,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u86 Z1540 86),Z5650,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2622 113),Z6278,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R Z7269 u82 82),(R u65 Z239 65)⟩,⟨Z980,Z5052,Z980,Z980⟩,⟨Z1897,Z5830,Z1897,Z1897⟩,⟨(R Z2881 u54 54),Z6498,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R Z7521 u88 88),(R u65 Z440 65)⟩,⟨Z1201,Z5187,Z1201,Z1201⟩,⟨(R u44 Z2148 44),Z5992,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3088 44),Z6719,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z618,Z4826,Z7767,Z618⟩,⟨Z1411,Z5311,Z1411,Z1411⟩,⟨(R u38 Z2366 38),Z6130,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3249 127),(R Z6907 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,Z7134,(R u65 Z116 65)⟩,⟨(R u79 Z787 79),Z4955,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1606,Z5694,Z1606,Z1606⟩,⟨(R Z2672 u36 36),(R Z6362 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3727,Z7332,(R u15 Z308 15)⟩,⟨Z1016,Z5089,Z1016,Z1016⟩,⟨(R u38 Z1935 38),Z5849,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 (R u105 Z2952 105) 113),Z6556,(R u113 (R u105 Z2952 105) 113),(R u113 (R u105 Z2952 105) 113)⟩⟩,⟨⟨Z489,Z4715,(R Z7565 u88 88),Z489⟩,⟨(R u90 Z1268 90),Z5236,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2180,Z6030,Z2180,Z2180⟩,⟨Z3124,(R Z6752 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z682,Z4848,Z682,Z682⟩,⟨(R u90 Z1431 90),Z5452,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2399 u102 102),Z6159,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3266 63),(R Z6955 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3559,(R (R Z7188 u82 82) u88 88),(R Z165 u36 36)⟩,⟨(R Z888 u26 26),Z4998,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6399 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z354,Z3765,Z7394,Z354⟩,⟨(R u86 Z1053 86),Z5131,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2025 u104 104),Z5868,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,Z6590,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),Z4755,Z7651,(R u15 Z531 15)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5262,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u44 Z2258 44),Z6067,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3177,(R Z6796 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z711,Z4883,Z711,Z711⟩,⟨Z1470,Z5491,Z1470,Z1470⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6196 u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3298 127),Z6993,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3397,(R Z7050 u82 82),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z742 79),Z4903,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u86 Z1528 86),Z5605,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2549 49),Z6244,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3618,(R Z7234 u82 82),(R u1 Z200 1)⟩,⟨(R Z967 u81 81),Z5038,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u100 Z1860 100),Z5818,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2837 127),Z6455,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3854,(R Z7501 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1176 u88 88),Z5173,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u105 Z2119 105),(R Z5964 u82 82),(R u105 Z2119 105),(R u105 Z2119 105)⟩,⟨(R u127 Z3061 127),(R Z6644 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z594,Z4783,Z7727,Z594⟩,⟨Z1388,Z5299,Z1388,Z1388⟩,⟨Z2352,Z6108,Z2352,Z2352⟩,⟨(R u63 Z3232 63),Z6878,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z7107,(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4925,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5657,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2633 113),Z6292,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3674,(R (R Z7277 u82 82) u104 104),(R u38 Z256 38)⟩,⟨Z984,Z5056,Z984,Z984⟩,⟨Z1917,Z5834,Z1917,Z1917⟩,⟨(R Z2885 u54 54),Z6519,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R Z7528 u88 88),(R u65 Z449 65)⟩,⟨(R Z1205 u22 22),Z5191,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2152 44),Z5999,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3101,Z6727,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z634 15),Z4832,(R Z7802 u104 104),(R u15 Z634 15)⟩,⟨(R Z1415 u26 26),Z5435,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2377,Z6135,Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R Z6916 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,(R Z7155 u104 104),(R u65 Z127 65)⟩,⟨(R u79 Z791 79),Z4961,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1628,Z5705,Z1628,Z1628⟩,⟨(R u100 Z2681 100),(R Z6368 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3735,Z7340,(R u15 Z320 15)⟩,⟨(R Z1020 u82 82),Z5095,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R u38 Z1945 38) u54 54),Z5854,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u113 (R u105 Z2958 105) 113),Z6566,(R u113 (R u105 Z2958 105) 113),(R u113 (R u105 Z2958 105) 113)⟩⟩,⟨⟨Z496,Z4738,(R Z7614 u104 104),Z496⟩,⟨(R Z1287 u81 81),Z5244,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,(R Z6035 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3137 63),(R Z6760 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z691,Z4854,Z691,Z691⟩,⟨(R u90 Z1435 90),Z5458,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z6972,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z173,Z3575,(R (R Z7202 u82 82) u88 88),Z173⟩,⟨Z934,Z5004,Z934,Z934⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6412,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z365,Z3794,Z7419,Z365⟩,⟨(R Z1075 u81 81),Z5137,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u38 Z2032 38),Z5872,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u90 Z2998 90),(R Z6602 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4761,(R Z7669 u104 104),(R u79 Z545 79)⟩,⟨Z1341,Z5266,Z1341,Z1341⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6072,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R Z3198 u54 54),(R Z6805 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z716,Z4887,Z716,Z716⟩,⟨Z1491,Z5497,Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z6203 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,Z7000,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41655 ok41655)
