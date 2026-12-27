import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s24452 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927833893154439208) (lf 90117) (lf 90117)) (node (lf 12550791339) (lf 954863182198407222) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056095482002) (lf 990896933730746424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 990902974870536240) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1286285) (lf 116559171977288) (lf 1286285) (lf 1286285)) (node (lf 93694038668630720082395158) (lf 1117010363385905238) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369941) (lf 891787497707962376) (lf 8389369941) (lf 8389369941)) (node (lf 8658034785) (lf 9002947967751213940810) (lf 8658034785) (lf 8658034785))) (node (node (lf 1515669) (lf 7822257242551085383708) (lf 1515669) (lf 1515669)) (node (lf 16980091067) (lf 1044957718492545036) (lf 16980091067) (lf 16980091067)) (node (lf 16040927463) (lf 7748542315054057996300) (lf 16040927463) (lf 16040927463)) (lf 3359031)) (node (node (lf 1400995) (lf 7896071247040891846696) (lf 1400995) (lf 1400995)) (node (lf 6107553867) (lf 1004406082137194534) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695729) (lf 103361341259812) (lf 62129722695729) (lf 62129722695729)) (lf 3309933))) (node (node (node (lf 73733) (lf 837765199141748782) (lf 73733) (lf 73733)) (node (lf 61026049810471) (lf 9298023806540972556346) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482325) (lf 1004413780866187334) (lf 16443482325) (lf 16443482325)) (node (lf 16980599003) (lf 7674755359649806499890) (lf 16980599003) (lf 16980599003))) (node (node (lf 13959807116) (lf 963886881576763476) (lf 13959807116) (lf 13959807116)) (node (lf 1405189058262908968) (lf 105012487553032) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 778327) (lf 891787497708060680) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 9003056058540317540434) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 7822347314543632957468) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 860290892853379092) (lf 516143) (lf 516143)) (node (lf 66527500509225) (lf 7305739396888977145876) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)) (node (node (lf 88859811120682653817520134) (lf 9150512894450206359592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738765) (lf 860285396771553322) (lf 6241738765) (lf 6241738765)) (node (lf 7986896947) (lf 127550597431332) (lf 7986896947) (lf 7986896947)) (lf 3424633))) (node (node (node (lf 13355835527) (lf 927848737836482614) (lf 13355835527) (lf 13355835527)) (node (lf 63225878470707) (lf 927847082797678656) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040021) (lf 111063493083210) (lf 2040021) (lf 2040021)) (node (lf 141304224719069) (lf 9002902921859335503928) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161436819) (lf 136352529055840) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184553) (lf 945860934235734024) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925349) (lf 7305757404690416893960) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 121506572181645) (lf 9298239962830412316700) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922744) (lf 122606686879780) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925227) (lf 8560226080294565445652) (lf 1925227) (lf 1925227)) (lf 3408207)) (node (node (lf 26940786663433) (lf 9150666016837537234984) (lf 26940786663433) (lf 26940786663433)) (node (lf 8191291231262545068174) (lf 108864469516336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681444) (lf 8560226090190170095654) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3473791))) (node (node (node (lf 5033271307) (lf 107214866743354) (lf 5033271307) (lf 5033271307)) (node (lf 16443138197) (lf 113256140750920) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 120959097733212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 8560235109484052758588) (lf 2105535) (lf 2105535))) (node (node (lf 14295474325) (lf 9150341751067296202780) (lf 14295474325) (lf 14295474325)) (node (lf 102816351084699) (lf 105012756086796) (lf 102816351084699) (lf 102816351084699)) (node (lf 860261) (lf 1044909887589253128) (lf 860261) (lf 860261)) (lf 3309867)) (node (node (lf 1564827) (lf 7896026211044618059816) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 115461539381284) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584210991) (lf 108856349163556) (lf 7584210991) (lf 7584210991)) (lf 3375457)) (node (node (lf 101716168335497) (lf 1080959575597318190) (lf 101716168335497) (lf 101716168335497)) (node (lf 16107839694) (lf 1004413779524010034) (lf 16107839694) (lf 16107839694)) (node (lf 8121147479) (lf 936849882931986480) (lf 8121147479) (lf 8121147479)) (lf 981891931620196380)))) (node (node (node (node (lf 155659) (lf 963862690173468712) (lf 155659) (lf 155659)) (node (lf 15772115115) (lf 927841585239539766) (lf 15772115115) (lf 15772115115)) (node (lf 7852433491) (lf 1098983324787834936) (lf 7852433491) (lf 7852433491)) (node (lf 136905641238713) (lf 990906273405468720) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1171591) (lf 10939531336) (lf 1171591) (lf 1171591)) (node (lf 100617327796375) (lf 105012488036360) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766869) (lf 74774038741000) (lf 139103053766869) (lf 139103053766869)) (node (lf 8657838145) (lf 990902975944425546) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959660571) (lf 864776895194464284) (lf 3959660571) (lf 3959660571)) (node (lf 1581245) (lf 1099000914021089292) (lf 1581245) (lf 1581245)) (node (lf 16040911047) (lf 8560226075896518934540) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 10773348921001831055364) (lf 9150449844055423057960) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519692063694858) (lf 936853736994242598) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 111225898279995991998988336) (lf 936859778536783908) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3441009))) (node (node (node (lf 303109) (lf 927848737299611694) (lf 303109) (lf 303109)) (node (lf 855780147877691534) (lf 9150539925943575281722) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 990900782491205702) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 9003001997752602951730) (lf 16846250203) (lf 16846250203))) (node (node (lf 1543675923) (lf 1117009268907638868) (lf 1543675923) (lf 1543675923)) (node (lf 1515703) (lf 860280996443275272) (lf 1515703) (lf 1515703)) (node (lf 1827023) (lf 1044909887320358920) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 33537050976269) (lf 8043735265026314502172) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 1004413777510744084) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 828743702544842772) (lf 136905372803303) (lf 136905372803303)) (lf 3260741)) (node (node (lf 100617059360903) (lf 954855486422417448) (lf 100617059360903) (lf 100617059360903)) (node (lf 893021) (lf 936853737262678058) (lf 893021) (lf 893021)) (node (lf 16846332147) (lf 891803990382477350) (lf 16846332147) (lf 16846332147)) (lf 3539321))) (node (node (node (lf 7305658333200028598407) (lf 107214598307894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 954868680561950784) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 945870283775557712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975676) (lf 8560226100085774745656) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1243039678052057092) (lf 1135043458626453624) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 67624059232299) (lf 105012488142856) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925351) (lf 7674737322161552801800) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 990878240020267148) (lf 7084333443002902364200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 696393) (lf 105015306240036) (lf 696393) (lf 696393)) (node (lf 16040943819) (lf 9003001981259928535060) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 57727112241161) (lf 819750796135940142) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 115461539381296) (lf 1712209) (lf 1712209)) (node (lf 16712114419) (lf 7453313361573549899818) (lf 16712114419) (lf 16712114419)) (lf 783715955829489692))) (node (node (node (lf 9597722763) (lf 1135014320964337722) (lf 9597722763) (lf 9597722763)) (node (lf 16443220117) (lf 1135023662652096584) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057755) (lf 127558314983528) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 7748542346939895201862) (lf 2023663) (lf 2023663))) (node (node (lf 1237127) (lf 7822203199355556839452) (lf 1237127) (lf 1237127)) (node (lf 9224227824150619963546) (lf 860288693293219852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 1044912086343516172) (lf 7315693605) (lf 7315693605)) (lf 3506479)) (node (node (lf 1826967) (lf 9297978760649094119464) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 127556167467044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 909824986230177828) (lf 16175194347) (lf 16175194347)) (lf 3490145)) (node (node (lf 101166412513416) (lf 1116988373153349678) (lf 101166412513416) (lf 101166412513416)) (node (lf 50033618214931) (lf 990896933328093234) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 1098979471933243440) (lf 16712130791) (lf 16712130791)) (lf 1134996726765027356)))) (node (node (node (node (lf 1335431) (lf 92369916264488) (lf 1335431) (lf 1335431)) (node (lf 1540266) (lf 9298113876334496874550) (lf 1540266) (lf 1540266)) (node (lf 6241820693) (lf 909832140706365500) (lf 6241820693) (lf 6241820693)) (node (lf 16712016057) (lf 1044950569250865200) (lf 16712016057) (lf 16712016057))) (node (node (lf 11745222791) (lf 138551552344136) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 105014501302310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944788) (lf 8560036922513145774088) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249018097) (lf 8560280156475442823248) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 864776896805077020) (lf 10537361547) (lf 10537361547)) (node (lf 16980123837) (lf 1004393986301149204) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 945837291111481364) (lf 15503777959) (lf 15503777959)) (lf 3244349)) (node (node (lf 30239724216359) (lf 981877083783888936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 990896932522786854) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140753663541480) (lf 1044949469739221028) (lf 140753663541480) (lf 140753663541480)) (lf 3539313))) (node (node (node (lf 1105927) (lf 95668451147822) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 9298276008120105762874) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248573974) (lf 122608834936902) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084845) (lf 8117414170323392626744) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 1080981571400237142) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 860288693024784392) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471084095471648) (lf 6936804508817045258248) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3227925)) (node (node (lf 85835946946058649289785356) (lf 9298113862040845713436) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 70922862534705) (lf 1004418175557320724) (lf 70922862534705) (lf 70922862534705)) (node (lf 132506789388457) (lf 8560136008302017871892) (lf 132506789388457) (lf 132506789388457)) (lf 3211591)) (node (node (lf 8486322021408760414342) (lf 963862685677174824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100948774286038799349235726) (lf 105014769844266) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315731) (lf 7305739406784581795878) (lf 16846315731) (lf 16846315731)) (lf 3391869))) (node (node (node (lf 9740205152082650513412) (lf 864793393975787578) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308986035) (lf 963875879816708160) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139035) (lf 1099000918584492112) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609204125884) (lf 9002956965054864048184) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1220755) (lf 7084306414808068325404) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665770) (lf 860268902083624972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990891) (lf 8560199052099731406856) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 270363) (lf 783718700582027304) (lf 270363) (lf 270363)) (node (lf 1459221260487163908) (lf 105015977410596) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15772246187) (lf 828753594659684388) (lf 15772246187) (lf 15772246187)) (lf 3408215)) (node (node (lf 31338833158153) (lf 864786790799114286) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412361) (lf 12818677808) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114405) (lf 8560181056392919564330) (lf 16712114405) (lf 16712114405)) (lf 878304192388087836))) (node (node (node (lf 11476787339) (lf 954870336271843392) (lf 11476787339) (lf 11476787339)) (node (lf 134152768077972) (lf 1117024657037197384) (lf 134152768077972) (lf 134152768077972)) (node (lf 8389369947) (lf 7305577260705321746440) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 936857581392625734) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 9297942725255005323292) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 1004411577950584844) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 1044912086343614476) (lf 16443580645) (lf 16443580645)) (lf 3260721)) (node (node (lf 4362346525) (lf 8043618178033072422952) (lf 4362346525) (lf 4362346525)) (node (lf 57729796874311) (lf 134155384815652) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943823) (lf 945857082320945188) (lf 16040943823) (lf 16040943823)) (lf 3195235)) (node (node (lf 1044936279962468488) (lf 7822257256844736544822) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361361107) (lf 1098983324385181746) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 936857579513495600) (lf 16577781943) (lf 16577781943)) (lf 819747502097350696)))) (node (node (node (node (lf 1597579) (lf 1116999921246863400) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1135007169977778230) (lf 1433647) (lf 1433647)) (node (lf 16443416787) (lf 1044940129527726140) (lf 16443416787) (lf 16443416787)) (node (lf 8389615675) (lf 120953527566384) (lf 8389615675) (lf 8389615675))) (node (node (lf 14026924173) (lf 113262784675918) (lf 14026924173) (lf 14026924173)) (node (lf 66524816023607) (lf 860264503768612872) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135028616763703452) (lf 8117333079141820743688) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3162371) (lf 8560280157574954451026) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 954848888547246108) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 860285395295158292) (lf 1564735) (lf 1564735)) (node (lf 57731273269289) (lf 846758097833033748) (lf 57731273269289) (lf 57731273269289)) (lf 3408193)) (node (node (lf 56628003266567) (lf 1134999473396187176) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315529803) (lf 122606687453222) (lf 7315529803) (lf 7315529803)) (node (lf 140753663492304) (lf 1098993765584617508) (lf 140753663492304) (lf 140753663492304)) (lf 3342709))) (node (node (node (lf 4765048839) (lf 1135002774548742190) (lf 4765048839) (lf 4765048839)) (node (lf 1369129474381430824) (lf 1080969471201968192) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430036119) (lf 1004418179181199434) (lf 14430036119) (lf 14430036119)) (node (lf 68726792364093) (lf 7674737348549831868472) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 1080983770423492698) (lf 12013723795) (lf 12013723795)) (node (lf 1515689) (lf 1004411577682149384) (lf 1515689) (lf 1515689)) (node (lf 942183) (lf 8117396129536604045320) (lf 942183) (lf 942183)) (lf 3375389)) (node (node (lf 85837127663780156267462668) (lf 1080949679992864796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268019740704) (lf 122605479493652) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1080992019110461608) (lf 7674755343157132083220) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457353)) (node (node (lf 31338833174565) (lf 8855419032465845207080) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967755) (lf 105015708942384) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 8117414160427787976742) (lf 2007157) (lf 2007157)) (lf 3359103))) (node (node (node (lf 1122437) (lf 927848738104918074) (lf 1122437) (lf 1122437)) (node (lf 12416606357) (lf 1135012667535917120) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675210) (lf 122609640243282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 8560181066288524214332) (lf 2105595) (lf 2105595))) (node (node (lf 14295474325) (lf 7895963154052764991516) (lf 14295474325) (lf 14295474325)) (node (lf 103916399648939) (lf 860278797688422412) (lf 103916399648939) (lf 103916399648939)) (node (lf 1597603) (lf 9002956938666584981512) (lf 1597603) (lf 1597603)) (lf 3309863)) (node (node (lf 188431) (lf 7084369471799921393704) (lf 188431) (lf 188431)) (node (lf 12027664488512367419398) (lf 111063492804644) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8389533805) (lf 91266713174052) (lf 8389533805) (lf 8389533805)) (lf 3391835)) (node (node (lf 57728186064937) (lf 8855301942174068244526) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965257) (lf 860290894866645042) (lf 7583965257) (lf 7583965257)) (node (lf 16443547861) (lf 1044928579286925354) (lf 16443547861) (lf 16443547861)) (lf 107212853280796))) (node (node (node (lf 13624500363) (lf 1080971125838446656) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 1117009263874277460) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 747672307484622856) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 1044943972449714246) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237141) (lf 819740900531290140) (lf 1237141) (lf 1237141)) (node (lf 1423205656265465884) (lf 1004418175020449804) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047274535) (lf 7453313345080875483148) (lf 7047274535) (lf 7047274535)) (lf 3227955)) (node (node (lf 319523) (lf 9297996775047603634216) (lf 319523) (lf 319523)) (node (lf 7047028745) (lf 1004400584578973734) (lf 7047028745) (lf 7047028745)) (node (lf 16040714415) (lf 891816085010481188) (lf 16040714415) (lf 16040714415)) (lf 3178857)) (node (node (lf 10994520702000933650442) (lf 864791188845625398) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056162730178) (lf 936853738202202168) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 70926621122617) (lf 108858899480624) (lf 70926621122617) (lf 70926621122617)) (lf 864783498371137576))))) (node (node (node (node (node (lf 155653) (lf 927848736896958504) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 100062001168438) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1044940129259290680) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125199416) (lf 1044946171204288560) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154239499) (lf 116561319460936) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407855654) (lf 1117024657037197408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820701) (lf 909801896485879816) (lf 6241820701) (lf 6241820701)) (node (lf 8658034753) (lf 8117513259410799607882) (lf 8658034753) (lf 8658034753))) (node (node (lf 1515657) (lf 837755299040804892) (lf 1515657) (lf 1515657)) (node (lf 12685107357) (lf 105012756578316) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 8117477196528920117260) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 1466531) (lf 8043645199630836695080) (lf 1466531) (lf 1466531)) (node (lf 7181295691) (lf 891817740720455718) (lf 7181295691) (lf 7181295691)) (node (lf 62129722499121) (lf 909835981346619428) (lf 62129722499121) (lf 62129722499121)) (lf 3285391))) (node (node (node (lf 106501) (lf 864786796906020910) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169870) (lf 102261024423994) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832803989) (lf 1004417079401119814) (lf 14832803989) (lf 14832803989)) (node (lf 16980598971) (lf 8117477217419641045042) (lf 16980598971) (lf 16980598971))) (node (node (lf 13959807112) (lf 981901280086278228) (lf 13959807112) (lf 13959807112)) (node (lf 1405189058732695592) (lf 122604673597448) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 778319) (lf 936823494652854280) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 9003056064037875679324) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 927827291588378652) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 891817739512496148) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 7748461254658811691028) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3547567)) (node (node (lf 100617059377319) (lf 9298086847040151207976) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480589) (lf 860288695306485802) (lf 7315480589) (lf 7315480589)) (node (lf 8255332435) (lf 1099005860212703268) (lf 8255332435) (lf 8255332435)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 954870335600754742) (lf 11208417415) (lf 11208417415)) (node (lf 11289668611578869858322) (lf 8855365002464456196160) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16644751572) (lf 122609103372362) (lf 16644751572) (lf 16644751572)) (node (lf 141304224522429) (lf 7674755362948341383224) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1220629) (lf 138551552344160) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1004418174752014344) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 8117414143935113560072) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 121508719730837) (lf 9298275991627431346204) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 105014769303588) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 936830093601931284) (lf 7315742795) (lf 7315742795)) (lf 3440975)) (node (node (lf 57727649128487) (lf 9298275998224501112872) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297806) (lf 122608834625584) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724918087124272316500) (lf 936839989206581286) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3506559))) (node (node (node (lf 2885902347) (lf 1080971125435793466) (lf 2885902347) (lf 2885902347)) (node (lf 12685090965) (lf 1080977167783411784) (lf 12685090965) (lf 12685090965)) (node (lf 1810525) (lf 122610311331932) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 8560280145480326545468) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 9297915703657241051164) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 122604942131212) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 666609713886167052) (lf 7047258149) (lf 7047258149)) (lf 3326251)) (node (node (lf 1826971) (lf 819747497601056808) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 122609640030244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927759) (lf 114354578391076) (lf 7449927759) (lf 7449927759)) (lf 3408225)) (node (node (lf 128105521160359) (lf 8855364992568851546158) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618231379) (lf 1004417078058942514) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 945857082320945200) (lf 8121147447) (lf 8121147447)) (lf 107212853477404)))) (node (node (node (node (lf 9518673074317735018500) (lf 963877533915988008) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8633913991695749628042) (lf 954863183003811894) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933397) (lf 1099000916973879352) (lf 5704933397) (lf 5704933397)) (node (lf 16712114361) (lf 1044949469739221040) (lf 16712114361) (lf 16712114361))) (node (node (lf 1433743) (lf 13087014984) (lf 1433743) (lf 1433743)) (node (lf 7010591510958326464662) (lf 105012756471820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733455517) (lf 747672308155727880) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050873) (lf 9003002010946742485066) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 7600923335263932383260) (lf 6107144219) (lf 6107144219)) (node (lf 12953559197) (lf 105013292859412) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 936825695555420172) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 10773348921001831055364) (lf 9298023796645367906344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 1004417077253636134) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991730552880) (lf 990902974870536228) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 954870335063883822) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 9298113878533520130106) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672326) (lf 1004423676470984774) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846250171) (lf 7305757431078695960632) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 1135023667417153620) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 105012487651336) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695248) (lf 74774038839304) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3326217)) (node (node (lf 51129237020685) (lf 954848889352650780) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 936853735786283028) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 9002839851673342902292) (lf 132506789404841) (lf 132506789404841)) (lf 3293509)) (node (node (lf 6715398561535624495238) (lf 8855392010868080934952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 761869) (lf 945860936517435434) (lf 761869) (lf 761869)) (node (lf 16443662547) (lf 936839987327270950) (lf 16443662547) (lf 16443662547)) (lf 3187075))) (node (node (node (lf 1122313) (lf 1080971125167358006) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 8855392024062220468288) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 1004418179583852624) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 936849884811231288) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182981046450943836164) (lf 6420223628153316507676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 122604674187272) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 8560181037701221892104) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 990895282651873428) (lf 783718698971414568) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 827465) (lf 122607492284452) (lf 827465) (lf 827465)) (node (lf 16040943787) (lf 1044916484659019796) (lf 16040943787) (lf 16040943787)) (lf 3293523)) (node (node (lf 31339370061861) (lf 7084387489496965791790) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465225) (lf 122609640030256) (lf 5436465225) (lf 5436465225)) (node (lf 16980549875) (lf 7674674290458467172394) (lf 16980549875) (lf 16980549875)) (lf 878297595318222876))) (node (node (node (lf 10403029131) (lf 105564055601216) (lf 10403029131) (lf 10403029131)) (node (lf 103366442500244) (lf 131948912312392) (lf 103366442500244) (lf 103366442500244)) (node (lf 53332555816989) (lf 1099005865245966440) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 9002920943954426413126) (lf 2023647) (lf 2023647))) (node (node (lf 1499287) (lf 783712103512260636) (lf 1499287) (lf 1499287)) (node (lf 1548349) (lf 1004403881369075724) (lf 1548349) (lf 1548349)) (node (lf 958565) (lf 76973061996556) (lf 958565) (lf 958565)) (lf 3522863)) (node (node (lf 1564815) (lf 7084387486198430908456) (lf 1564815) (lf 1564815)) (node (lf 5436416071) (lf 12818677796) (lf 5436416071) (lf 5436416071)) (node (lf 16175194343) (lf 846777889042399268) (lf 16175194343) (lf 16175194343)) (lf 3514795)) (node (node (lf 127555698237606) (lf 1135002771931267118) (lf 127555698237606) (lf 127555698237606)) (node (lf 12470404365078758055954) (lf 1044940128856637490) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16712130743) (lf 891816085010481200) (lf 16712130743) (lf 16712130743)) (lf 1135014318951071772)))) (node (node (node (node (lf 1597575) (lf 107213658783784) (lf 1597575) (lf 1597575)) (node (lf 1392780) (lf 963870382258569270) (lf 1392780) (lf 1392780)) (node (lf 64327672045589) (lf 936853738470637628) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445854497302812360888) (lf 115455969345584) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892706439) (lf 954876383787122766) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 105014769737770) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510666338460) (lf 747672312182259720) (lf 121510666338460) (lf 121510666338460)) (node (lf 17249018049) (lf 990906274479308880) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550643867) (lf 8855301932278463594524) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472861) (lf 860280997248581652) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908841) (lf 990873288056274964) (lf 1908841) (lf 1908841)) (lf 3277117)) (node (node (lf 56628003282983) (lf 92365419773992) (lf 56628003282983) (lf 56628003282983)) (node (lf 1053962173196812426) (lf 1004423674323501094) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507124957392) (lf 114356457701412) (lf 132507124957392) (lf 132507124957392)) (lf 3178869))) (node (node (node (lf 2617319431) (lf 107214061436974) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688745) (lf 927847081589669952) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134471) (lf 1098987173548294214) (lf 14430134471) (lf 14430134471)) (node (lf 70926889558125) (lf 8560136028093227171896) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10403094675) (lf 1117010368419266646) (lf 10403094675) (lf 10403094675)) (node (lf 12953526441) (lf 1004403881100640264) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450596896) (lf 7305739390291907379208) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3277077)) (node (node (lf 85837127537679366701088780) (lf 981870487116922908) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241712) (lf 990896931314827284) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835899561) (lf 7453376399873705295892) (lf 136904835899561) (lf 136904835899561)) (lf 3293511)) (node (node (lf 8486322024707295297670) (lf 8855401018067335692328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 122606955888682) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 7674674288259443916838) (lf 16846315699) (lf 16846315699)) (lf 3416479))) (node (node (node (lf 9740205152082650513412) (lf 878307492936286266) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 9298122889031309770816) (lf 16308920467) (lf 16308920467)) (node (lf 120410684874907) (lf 990907379560972370) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 8560280143281303289912) (lf 1007727) (lf 1007727))) (node (node (lf 14295408787) (lf 756690504137375772) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 1004384090159480844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 8117504215927661133832) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 270359) (lf 8855220874082240544808) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 122608163455012) (lf 1630279) (lf 1630279)) (node (lf 1126030764498567338) (lf 936839987327189028) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3424599)) (node (node (lf 57728185999397) (lf 7600923345159537033262) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434569) (lf 14966161456) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712114389) (lf 8560226092389193351210) (lf 16712114389) (lf 16712114389)) (lf 864780749122306076))) (node (node (node (lf 13624270987) (lf 981891934036115520) (lf 13624270987) (lf 13624270987)) (node (lf 134153036513428) (lf 1080977167783559246) (lf 134153036513428) (lf 134153036513428)) (node (lf 6241869853) (lf 7748299118475156291592) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 8117513257211776352326) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 6863008536317934354460) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 909832137485139980) (lf 68723839311901) (lf 68723839311901)) (node (lf 16376463589) (lf 76973062094860) (lf 16376463589) (lf 16376463589)) (lf 3309873)) (node (node (lf 6509830173) (lf 837761896110571560) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 860280998456541222) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 990893079265738788) (lf 16040943791) (lf 16040943791)) (lf 3260771)) (node (node (lf 127555698237576) (lf 837769592691966006) (lf 127555698237576) (lf 127555698237576)) (node (lf 120410819158163) (lf 1099000916571226162) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577650871) (lf 945864778902454320) (lf 16577650871) (lf 16577650871)) (lf 878301994170105896)))) (node (node (node (node (lf 1597587) (lf 1134999476013858856) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 864793387868880954) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916693) (lf 105015977803836) (lf 14295916693) (lf 14295916693)) (node (lf 8255135803) (lf 1098999263142838320) (lf 8255135803) (lf 8255135803))) (node (node (lf 14026924169) (lf 1080977173353726030) (lf 14026924169) (lf 14026924169)) (node (lf 66524279136297) (lf 1004379691844468744) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297895580) (lf 8560054936911655288840) (lf 138553297895580) (lf 138553297895580)) (node (lf 3187075) (lf 990907373990936658) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 85768350007324) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 1004400583371014164) (lf 532543) (lf 532543)) (node (lf 66528037642313) (lf 945837291111579668) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 88858040197222780681601030) (lf 7822347321140702724136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 761931) (lf 1098983323579875366) (lf 761931) (lf 761931)) (node (lf 1990771) (lf 1044956066809085988) (lf 1990771) (lf 1990771)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 1135014320159031342) (lf 11208302727) (lf 11208302727)) (node (lf 1369155862660497448) (lf 1116998268757803072) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9076798001593970114710) (lf 1004423676739420234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 7748524324844804292664) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161207443) (lf 1117012567442522202) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 909832137216704520) (lf 16711622825) (lf 16711622825)) (node (lf 942187) (lf 8560117987306438590472) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 85837127663781805736230924) (lf 1116978477548699676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115624304824) (lf 1098983322371915796) (lf 106115624304824) (lf 106115624304824)) (node (lf 1117020816129425576) (lf 8117477200926966628372) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490121)) (node (node (lf 22542605918217) (lf 1080956277062631464) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300559) (lf 122607894986800) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528306159701) (lf 8560181054193896308774) (lf 66528306159701) (lf 66528306159701)) (lf 3383707))) (node (node (node (lf 1384585) (lf 954870335869190202) (lf 1384585) (lf 1384585)) (node (lf 16443187379) (lf 9150666030031676768320) (lf 16443187379) (lf 16443187379)) (node (lf 8191345281055680184474) (lf 1098993770618060882) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 8117477222917199183932) (lf 2105591) (lf 2105591))) (node (node (lf 1220741) (lf 8043537106642709839900) (lf 1220741) (lf 1220741)) (node (lf 103916399648923) (lf 1004393985764278284) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 8560280116893024223240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424553)) (node (node (lf 86441664369572614215221262) (lf 819747495990444072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106405347334) (lf 122609103093796) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13429788193594314408036) (lf 990885382684229668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473755)) (node (node (lf 57727649128457) (lf 9150449847353957941294) (lf 57727649128457) (lf 57727649128457)) (node (lf 7584096337) (lf 891817741525762098) (lf 7584096337) (lf 7584096337)) (node (lf 9298276040563618513108) (lf 909824986230177840) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 927848736091652124))) (node (node (node (lf 1155085) (lf 1135012670153392192) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 1135023662652194900) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389402717) (lf 74770012209160) (lf 8389402717) (lf 8389402717)) (node (lf 8658067553) (lf 7748569370736682729546) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237129) (lf 9150404801462079504412) (lf 1237129) (lf 1237129)) (node (lf 12953559227) (lf 990896930777956364) (lf 12953559227) (lf 12953559227)) (node (lf 7449927719) (lf 7674674273965792755724) (lf 7449927719) (lf 7449927719)) (lf 3277107)) (node (node (lf 352291) (lf 864783492264230952) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 860288695038050342) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855513644349823500462) (lf 936852081955274788) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625)) (node (node (lf 10994736881380318601250) (lf 7822284278442500816950) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8043744303020015894674) (lf 1004417078461595704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306077753) (lf 1098987168514752560) (lf 66528306077753) (lf 66528306077753)) (lf 878307491728326696))))) (node (node (node (node (node (lf 90119) (lf 954855490918711336) (lf 90119) (lf 90119)) (node (lf 15772016811) (lf 1116992771199664182) (lf 15772016811) (lf 15772016811)) (node (lf 6241820755) (lf 105015709368376) (lf 6241820755) (lf 6241820755)) (node (lf 16712130793) (lf 111057922768944) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301985295) (lf 117660831105096) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1135039055815114848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 990866690986508296) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969249) (lf 945866979670638666) (lf 8657969249) (lf 8657969249))) (node (node (lf 101165137297544) (lf 8855274910680699322396) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091067) (lf 122604942622732) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 909804097791148044) (lf 15638257863) (lf 15638257863)) (lf 3211577)) (node (node (lf 1315073083908046852) (lf 864783493874843688) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7181262859) (lf 1004411579695415334) (lf 7181262859) (lf 7181262859)) (node (lf 62129454063665) (lf 990900775847247908) (lf 62129454063665) (lf 62129454063665)) (lf 3375473))) (node (node (node (lf 2483200005) (lf 878307492130979886) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122137102) (lf 1135009369000837178) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416725) (lf 945864786217418822) (lf 16443416725) (lf 16443416725)) (node (lf 16846315739) (lf 909824988512075826) (lf 16846315739) (lf 16846315739))) (node (node (lf 13959790728) (lf 116561319559252) (lf 13959790728) (lf 13959790728)) (node (lf 12953526455) (lf 860278797419986952) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 945830694041813000) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 1098999263142969436) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025429) (lf 9150512887853136592924) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564859) (lf 1004411578487455764) (lf 1564859) (lf 1564859)) (node (lf 108807456308923179341512744) (lf 8117396136133673811988) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)) (node (node (lf 96218610196615) (lf 7896161319033439420456) (lf 96218610196615) (lf 96218610196615)) (node (lf 893009) (lf 891817740988891178) (lf 893009) (lf 893009)) (node (lf 8255332403) (lf 134148204101668) (lf 8255332403) (lf 8255332403)) (lf 3473785))) (node (node (node (lf 13355901063) (lf 963877534855512118) (lf 13355901063) (lf 13355901063)) (node (lf 11289920813158002606098) (lf 9150512907644345892928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1098989372571549770) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 8117477220718175928376) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1243008891726479364) (lf 1117024662070427760) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1531963) (lf 990896930509520904) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 8560136001704948105224) (lf 1876163) (lf 1876163)) (lf 3473695)) (node (node (lf 121508719730829) (lf 6715398561528040243240) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 12818186276) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 8560235087493820203028) (lf 7315742763) (lf 7315742763)) (lf 3457359)) (node (node (lf 31338833174537) (lf 6863008546213539004462) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 111063492804656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781798484) (lf 9003001991155533185062) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 756694358065217564))) (node (node (node (lf 5033517067) (lf 1116999922454822970) (lf 5033517067) (lf 5033517067)) (node (lf 16443220153) (lf 1080980466318344264) (lf 16443220153) (lf 16443220153)) (node (lf 53332555817045) (lf 1098999268176199772) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 990895279363031100) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 6862972507520915324956) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 860285394758287372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 7453151215494289850380) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 1237135) (lf 8855256902879259574312) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 120959097602084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 120952453464100) (lf 7449927727) (lf 7449927727)) (lf 3440993)) (node (node (lf 128104447402121) (lf 8855392014166615818286) (lf 128104447402121) (lf 128104447402121)) (node (lf 63227757764691) (lf 945860937054306354) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986667575) (lf 1044936275599491120) (lf 7986667575) (lf 7986667575)) (lf 1080971123422527516)))) (node (node (node (node (lf 1138823) (lf 981877088682983464) (lf 1138823) (lf 1138823)) (node (lf 12684976269) (lf 8855392018564662329398) (lf 12684976269) (lf 12684976269)) (node (lf 64327135158293) (lf 891817742196850748) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018089) (lf 114356457701424) (lf 17249018089) (lf 17249018089))) (node (node (lf 1695887) (lf 131954482479176) (lf 1695887) (lf 1695887)) (node (lf 9076653869361651925158) (lf 105013293342740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 6789149491433807593480) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 1098989367538319434) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107389979) (lf 7822284264148849655836) (lf 6107389979) (lf 6107389979)) (node (lf 16980123837) (lf 122605478903828) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 990868891083964428) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 1315106069256880132) (lf 927833887450136616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1053962173398212802) (lf 945860936248999974) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192074449) (lf 111057922768932) (lf 132507192074449) (lf 132507192074449)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 963877534318641198) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 1116994970223116346) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12617996332616565440534) (lf 1044943978019749958) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846119099) (lf 7453331383668640809016) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 981902379597906006) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 860285394489851912) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600452128) (lf 1098953083654111240) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457291)) (node (node (lf 51131384569877) (lf 8855392004271011168284) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222010417) (lf 1004417076045676564) (lf 35738222010417) (lf 35738222010417)) (node (lf 136904835915945) (lf 7305757411287486660628) (lf 136904835915945) (lf 136904835915945)) (lf 3342661)) (node (node (lf 8486322024707362447522) (lf 9150539916047970631720) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 892941) (lf 990896932791222314) (lf 892941) (lf 892941)) (node (lf 16443662515) (lf 990883183661023270) (lf 16443662515) (lf 16443662515)) (lf 3219847))) (node (node (node (lf 1188972292462395396) (lf 1116999922186387510) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16308953267) (lf 9150539929242110165056) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439131) (lf 1044949475577888848) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606779068) (lf 8117513249515194957880) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1243039678521843716) (lf 6715371533333206204444) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 67623924949035) (lf 1098983321566609416) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 891787500258377736) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 990895282651873420) (lf 7822203205952626606120) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 827477) (lf 105015708942372) (lf 827477) (lf 827477)) (node (lf 16846250187) (lf 9003056024455457079316) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 26940786647049) (lf 7822257252446690033710) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223439) (lf 120959097602096) (lf 6510223439) (lf 6510223439)) (node (lf 16443662549) (lf 7674737340853250474026) (lf 16443662549) (lf 16443662549)) (lf 878301993364799516))) (node (node (node (lf 11476770955) (lf 107215269199936) (lf 11476770955) (lf 11476770955)) (node (lf 134153036562610) (lf 136347495694408) (lf 134153036562610) (lf 134153036562610)) (node (lf 6241869909) (lf 134153237332076) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 8117504250012521594950) (lf 2023615) (lf 2023615))) (node (node (lf 1761431) (lf 8855220867485170778140) (lf 1761431) (lf 1761431)) (node (lf 35738222026781) (lf 860290892316508172) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 846753699786522636) (lf 7852564517) (lf 7852564517)) (lf 3211569)) (node (node (lf 1826959) (lf 837761894499958824) (lf 1826959) (lf 1826959)) (node (lf 7047028807) (lf 14966161444) (lf 7047028807) (lf 7047028807)) (node (lf 16175194319) (lf 891813885987192868) (lf 16175194319) (lf 16175194319)) (lf 3539297)) (node (node (lf 127554691580040) (lf 9150666020136072118318) (lf 127554691580040) (lf 127554691580040)) (node (lf 12470512451469814947858) (lf 105015306715186) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577880279) (lf 1044938474622779440) (lf 16577880279) (lf 16577880279)) (lf 783718705078321192)))) (node (node (node (node (lf 1204363) (lf 1080956280485314600) (lf 1204363) (lf 1204363)) (node (lf 12617859212) (lf 1080963973644025910) (lf 12617859212) (lf 12617859212)) (node (lf 7852433429) (lf 945860937725395004) (lf 7852433429) (lf 7852433429)) (node (lf 2056315) (lf 1098993765584617520) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 963883583041880142) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 114362027860048) (lf 1515577) (lf 1515577)) (node (lf 1135028616763703452) (lf 7305676339897124077576) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17248952513) (lf 1044949470007853136) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698127515) (lf 9150449837458353291292) (lf 14698127515) (lf 14698127515)) (node (lf 1548445) (lf 105013292957716) (lf 1548445) (lf 1548445)) (node (lf 66527500755017) (lf 1044916484390027284) (lf 66527500755017) (lf 66527500755017)) (lf 3350935)) (node (node (lf 30239724199943) (lf 1080956277062434856) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 1044940128051331110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541456) (lf 990907372917112868) (lf 140753663541456) (lf 140753663541456)) (lf 3277173))) (node (node (node (lf 4764803079) (lf 1080971124630487086) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 954868679756546112) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577650899) (lf 1099000917913403462) (lf 16577650899) (lf 16577650899)) (node (lf 68727329366109) (lf 846777892263657528) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013707411) (lf 1135024766928781398) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 860290892048072712) (lf 1581241) (lf 1581241)) (node (lf 843877) (lf 7674674271766769500168) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 85837127663781805736280084) (lf 8855419025868775440412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 1044940126843371540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803241) (lf 8117459186528457113620) (lf 136905372803241) (lf 136905372803241)) (lf 3375433)) (node (node (lf 1384489) (lf 9298122875837170237480) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 1098983323848310826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 8560118003799113007142) (lf 16309182643) (lf 16309182643)) (lf 3441021))) (node (node (node (lf 1122439) (lf 102265520717882) (lf 1122439) (lf 1122439)) (node (lf 8929061901273685835922) (lf 1080969471202164800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 1044950575089516626) (lf 138003407855771) (lf 138003407855771)) (node (lf 974959) (lf 990893080339775544) (lf 974959) (lf 974959))) (node (node (lf 10537312389) (lf 7600815248872875294748) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 105012755988492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 8560226073697495678984) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 270351) (lf 9150368779262130241576) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 108864469516324) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194667) (lf 990883183660941348) (lf 7584194667) (lf 7584194667)) (lf 3490135)) (node (node (lf 57727112224777) (lf 7822284274044454305838) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 134153237332016) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 8117513241818613563434) (lf 16980549861) (lf 16980549861)) (lf 878307490923020316))) (node (node (node (lf 11476885643) (lf 107215269396544) (lf 11476885643) (lf 11476885643)) (node (lf 134153036562580) (lf 1117005965339394126) (lf 134153036562580) (lf 134153036562580)) (node (lf 6510321749) (lf 8559955857719852957704) (lf 6510321749) (lf 6510321749)) (node (lf 2105473) (lf 990900776921169990) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 7084369465202851627036) (lf 14429642887) (lf 14429642887)) (node (lf 1423205656265465914) (lf 1004413776973873164) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892455) (lf 7453286323483111211020) (lf 1892455) (lf 1892455)) (lf 3162419)) (node (node (lf 6510092321) (lf 8855274917277769089064) (lf 6510092321) (lf 6510092321)) (node (lf 7047094345) (lf 105014500917286) (lf 7047094345) (lf 7047094345)) (node (lf 16040911055) (lf 1044936275599491108) (lf 16040911055) (lf 16040911055)) (lf 3309923)) (node (node (lf 1400875) (lf 9150422830154240180278) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 891817741928415288) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 990900775847247920) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 837761900606865448)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135014319756378152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060971) (lf 7822284280641524072506) (lf 61026184060971) (lf 61026184060971)) (node (lf 134705007206611) (lf 1098983325056270396) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599027) (lf 134148204101680) (lf 16980599027) (lf 16980599027))) (node (node (lf 14026907785) (lf 1117005970372755534) (lf 14026907785) (lf 14026907785)) (node (lf 66524816023593) (lf 860268901815189512) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 828737101985349640) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 9003002015344788996178) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 1080949679992668188) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 860288693830090772) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 990873288056373268) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)) (node (node (lf 88859811120685952419553314) (lf 927833888658145320) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 893003) (lf 1099000915765919782) (lf 893003) (lf 893003)) (node (lf 7852679251) (lf 120953527566372) (lf 7852679251) (lf 7852679251)) (lf 3375481))) (node (node (node (lf 13355786375) (lf 878304194132918326) (lf 13355786375) (lf 13355786375)) (node (lf 1369155863667154984) (lf 1135012667535720512) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1761493) (lf 1044946177043005514) (lf 1761493) (lf 1761493)) (node (lf 114852675792889672658288700) (lf 8117459206319666413624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 1135026965952036954) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 1004413776705437704) (lf 2039993) (lf 2039993)) (node (lf 13060808272824844976162) (lf 828737105475076104) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3440925)) (node (node (lf 86322065875085) (lf 1134992876326617116) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151800) (lf 1099000914557960212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1117024664621465768) (lf 909808495837659156) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162443)) (node (node (lf 57727112241189) (lf 1116985074618466344) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967751) (lf 105015977410608) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867093) (lf 7674755353052736733222) (lf 68727597867093) (lf 68727597867093)) (lf 3408255))) (node (node (node (lf 1138699) (lf 963877535123947578) (lf 1138699) (lf 1138699)) (node (lf 12685041813) (lf 9298239982621621616704) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029675162) (lf 1099000918718709842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 909830486070214716) (lf 2105583) (lf 2105583))) (node (node (lf 14295408773) (lf 756690505747988508) (lf 14295408773) (lf 14295408773)) (node (lf 103916399583387) (lf 860280996711710732) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 990866692060708872) (lf 1876069) (lf 1876069)) (lf 3162411)) (node (node (lf 1269911) (lf 7600878305864728363048) (lf 1269911) (lf 1269911)) (node (lf 12027736550504451858438) (lf 114362027737124) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1957999) (lf 101158828245028) (lf 1957999) (lf 1957999)) (lf 3490139)) (node (node (lf 57728185999369) (lf 9298023799943902789678) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 1004411580500721714) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 891813885987192880) (lf 2023543) (lf 2023543)) (lf 954870333855924252))) (node (node (node (lf 1155211) (lf 1135014321366990912) (lf 1155211) (lf 1155211)) (node (lf 30239992635415) (lf 9150666041026793046100) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 828737101985251336) (lf 6510321693) (lf 6510321693)) (node (lf 8658067521) (lf 8117504252211544850506) (lf 8658067521) (lf 8658067521))) (node (node (lf 1515671) (lf 837755297430192156) (lf 1515671) (lf 1515671)) (node (lf 1548475) (lf 1004423672578670604) (lf 1548475) (lf 1548475)) (node (lf 7986798631) (lf 828739304498331660) (lf 7986798631) (lf 7986798631)) (lf 3309875)) (node (node (lf 417827) (lf 7600923341861002149928) (lf 417827) (lf 417827)) (node (lf 12101532530700077023240) (lf 1004403883113906214) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1974385) (lf 990895278289027108) (lf 1974385) (lf 1974385)) (lf 3309929)) (node (node (lf 10994736874783047434250) (lf 864791190456238134) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 945860937456959544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515496) (lf 936859778536783920) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 92369916067880))))) (node (node (node (node (node (lf 155655) (lf 954870334661230632) (lf 155655) (lf 155655)) (node (lf 12550758539) (lf 1135007169977581622) (lf 12550758539) (lf 12550758539)) (node (lf 64327672045651) (lf 122607895412792) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114409) (lf 1098989367538040880) (lf 16712114409) (lf 16712114409))) (node (node (lf 1171595) (lf 119859854393416) (lf 1171595) (lf 1171595)) (node (lf 101717107957927) (lf 9298276037806919712880) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 1044909887320260616) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 9002956974950468698186) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 1098983321835044876) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257831) (lf 9002920912068589207564) (lf 15638257831) (lf 15638257831)) (lf 3277113)) (node (node (lf 1315106069458231330) (lf 8855301938875533361192) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 58829979639883) (lf 909832139229970470) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991999184976) (lf 1044943972181000228) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3408241))) (node (node (node (lf 172037) (lf 107214061240366) (lf 172037) (lf 172037)) (node (lf 91277957943849737030778894) (lf 954865382027067450) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269653364884) (lf 1004418178912763974) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315707) (lf 8117504239017405317170) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1080980471888609364) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 1004393985495842824) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 990866690986606600) (lf 1827031) (lf 1827031)) (lf 3227913)) (node (node (lf 33537319477269) (lf 9298086840443081441308) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 909832138022010900) (lf 1564855) (lf 1564855)) (node (lf 108807751456828358694338600) (lf 8560117993903508357140) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205)) (node (node (lf 100616656707719) (lf 8043735271623384268840) (lf 100616656707719) (lf 100616656707719)) (node (lf 663565) (lf 909832139498405930) (lf 663565) (lf 663565)) (node (lf 7718199347) (lf 828753594659766310) (lf 7718199347) (lf 7718199347)) (lf 3506553))) (node (node (node (lf 13356032135) (lf 981891933365026870) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 9298086860234290741312) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 1099000918181838922) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 8117504242315940200504) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1243039678521843730) (lf 1135039060579942512) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 33539064487979) (lf 1044940126038065160) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 846751503984590856) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 846763051944411276) (lf 6862972514117985091624) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728707) (lf 14965669924) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 8560280123490093989908) (lf 7181262891) (lf 7181262891)) (lf 3490127)) (node (node (lf 57728185999399) (lf 7822239238048180518958) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 122609103093808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566740) (lf 1044926380263669798) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 878294296783290396))) (node (node (node (lf 80396297311661228071944203) (lf 1135009371618508858) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16443187349) (lf 1117009263874179144) (lf 16443187349) (lf 16443187349)) (node (lf 6510321755) (lf 127556167499880) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 9003056046445689634876) (lf 2056383) (lf 2056383))) (node (node (lf 1237139) (lf 7084333436405832597532) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029082) (lf 1004400582834143244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 893029) (lf 909804095509135372) (lf 893029) (lf 893029)) (lf 3440943)) (node (node (lf 1564823) (lf 9150404808059149271080) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 122610311200804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 127550328537124) (lf 7449731119) (lf 7449731119)) (lf 3473761)) (node (node (lf 128105521160329) (lf 1080959575597514798) (lf 128105521160329) (lf 128105521160329)) (node (lf 63228026216531) (lf 1004418177570586674) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 101162317971504) (lf 16712130803) (lf 16712130803)) (lf 1116999920441557020)))) (node (node (node (node (lf 1204359) (lf 981891932425502760) (lf 1204359) (lf 1204359)) (node (lf 12617859212) (lf 9150539923744552026166) (lf 12617859212) (lf 12617859212)) (node (lf 7852499029) (lf 1004411581171810364) (lf 7852499029) (lf 7852499029)) (node (lf 17249018041) (lf 990907372917112880) (lf 17249018041) (lf 17249018041))) (node (node (lf 11745222795) (lf 136352529055816) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 12818571300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 8117315064743311228936) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050817) (lf 8560235120479169036368) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361555) (lf 7896071240443822080028) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 860278798225293332) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 1044912086612508684) (lf 16577781927) (lf 16577781927)) (lf 3522875)) (node (node (lf 1368103) (lf 954855485617012776) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1004418176765280294) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419314385) (lf 990906273405468708) (lf 141303419314385) (lf 141303419314385)) (lf 3506545))) (node (node (node (lf 81373256810629) (lf 981891932828155950) (lf 81373256810629) (lf 81373256810629)) (node (lf 1071961176664227982) (lf 1135009369001033786) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 108864469827654) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 7674692312553558081592) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 117660831187030) (lf 5570453523) (lf 5570453523)) (node (lf 12416639145) (lf 1004400582565707784) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 7453286321284087955464) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178773)) (node (node (lf 51131384569869) (lf 9150539909450900865052) (lf 51131384569869) (lf 51131384569869)) (node (lf 35737953509409) (lf 945860935041040404) (lf 35737953509409) (lf 35737953509409)) (node (lf 136905372803301) (lf 7674692292762348781588) (lf 136905372803301) (lf 136905372803301)) (lf 3162439)) (node (node (lf 8486285992611741450374) (lf 9298113868637915480104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 1044940128319766570) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 1044926379994775590) (lf 16577880243) (lf 16577880243)) (lf 3375485))) (node (node (node (lf 1188989884648439812) (lf 1135014320695902262) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12550824083) (lf 9298113881832055013440) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 114362027966544) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054572732) (lf 8560235107285029503032) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537312403) (lf 6862945485923151052828) (lf 10537312403) (lf 10537312403)) (node (lf 94902964506261946789871642) (lf 1099000913752653832) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892515) (lf 8117477194329896861704) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 990895282651824268) (lf 7895990182247599030312) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 696325) (lf 122607894986788) (lf 696325) (lf 696325)) (node (lf 16846250155) (lf 91262686642212) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 57727649128485) (lf 9150422825756193669166) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965263) (lf 127556167467056) (lf 7583965263) (lf 7583965263)) (node (lf 16980582645) (lf 8117459198623085019178) (lf 16980582645) (lf 16980582645)) (lf 837759151358033948))) (node (node (node (lf 13624254603) (lf 927848738507571264) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675520901268) (lf 138546787385416) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 68725718605909) (lf 134155384815724) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 8560226107782356140102) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 9150368772665060474908) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 891817738975625228) (lf 68723839311931) (lf 68723839311931)) (node (lf 827429) (lf 936825693676109836) (lf 827429) (lf 827429)) (lf 3244337)) (node (node (lf 999903581216882830) (lf 7822257249148155150376) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 4899528713) (lf 134153237332004) (lf 4899528713) (lf 4899528713)) (node (lf 16175194287) (lf 936849882931986468) (lf 16175194287) (lf 16175194287)) (lf 3162467)) (node (node (lf 1044936279962468488) (lf 7084387493895012302902) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12470512453668838203410) (lf 122607492759602) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16577880247) (lf 103361341259824) (lf 16577880247) (lf 16577880247)) (lf 878297596123529256)))) (node (node (node (node (lf 1335435) (lf 1080971124227833896) (lf 1335435) (lf 1335435)) (node (lf 1540236) (lf 1116992771199860790) (lf 1540236) (lf 1540236)) (node (lf 14832804051) (lf 990896933999181884) (lf 14832804051) (lf 14832804051)) (node (lf 8389615707) (lf 1044956066809086000) (lf 8389615707) (lf 8389615707))) (node (node (lf 9597722761) (lf 981897981551394894) (lf 9597722761) (lf 9597722761)) (node (lf 35737953558569) (lf 12818677855) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297944732) (lf 7674611221371986198536) (lf 138553297944732) (lf 138553297944732)) (node (lf 1157563659344281792) (lf 9003056057440805912656) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12550627475) (lf 9298023790048298139676) (lf 12550627475) (lf 12550627475)) (node (lf 2072765) (lf 122605479002132) (lf 2072765) (lf 2072765)) (node (lf 66527500754985) (lf 1098959680723779604) (lf 66527500754985) (lf 66527500754985)) (lf 3375425)) (node (node (lf 56628540203047) (lf 1116985074618269736) (lf 56628540203047) (lf 56628540203047)) (node (lf 663627) (lf 105014501408806) (lf 663627) (lf 663627)) (node (lf 1153054011731804368) (lf 1044950569250865188) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3309941))) (node (node (node (lf 2617434119) (lf 1116999921649516590) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446953) (lf 105559559307328) (lf 62126769446953) (lf 62126769446953)) (node (lf 16577650887) (lf 945866985240674378) (lf 16577650887) (lf 16577650887)) (node (lf 68727329366077) (lf 7453376419664914595896) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161191059) (lf 119859854442586) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 891817738707189768) (lf 16711688377) (lf 16711688377)) (node (lf 876647) (lf 7748461248061741924360) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 85837127663781805736280076) (lf 9298140883638609985564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288176160) (lf 105013293449236) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117024664621465828) (lf 8560181044298291658772) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424585)) (node (node (lf 26940786663461) (lf 981877084186689576) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300615) (lf 105015306240048) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056519836713138) (lf 828753598149492774) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506557))) (node (node (node (lf 11342520455) (lf 107214866546746) (lf 11342520455) (lf 11342520455)) (node (lf 12685090995) (lf 1116998268757999680) (lf 12685090995) (lf 12685090995)) (node (lf 138003407790235) (lf 115461539594322) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 7748524327043827548220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286293) (lf 7822176177757792567324) (lf 1286293) (lf 1286293)) (node (lf 94905178124557991190806554) (lf 122604942032908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990851) (lf 8117513223126915891208) (lf 1990851) (lf 1990851)) (lf 3227943)) (node (node (lf 221207) (lf 6863008542915004121128) (lf 221207) (lf 221207)) (node (lf 12027736550504854519879) (lf 122608834625572) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 8389501035) (lf 1044926379994693668) (lf 8389501035) (lf 8389501035)) (lf 3359067)) (node (node (lf 31339370061833) (lf 864786792409727022) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223433) (lf 860288695843356722) (lf 6510223433) (lf 6510223433)) (node (lf 16980549845) (lf 9003001993354556440618) (lf 16980549845) (lf 16980549845)) (lf 89620667236380))) (node (node (node (lf 13624369291) (lf 1080969474624847936) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 981901273442500692) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 9002677715489687502856) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 9003002008747719229510) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 7822239228152575868956) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656064114716) (lf 945860934504169484) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047274567) (lf 7305739392490930634764) (lf 7047274567) (lf 7047274567)) (lf 3195187)) (node (node (lf 303139) (lf 9150422822457658785832) (lf 303139) (lf 303139)) (node (lf 5436416009) (lf 860285396503117862) (lf 5436416009) (lf 5436416009)) (node (lf 16040911023) (lf 101162317971492) (lf 16040911023) (lf 16040911023)) (lf 3342691)) (node (node (lf 32438747488267) (lf 9297996782744185028662) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092909203) (lf 1004411580903374904) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 1044943972181000240) (lf 2039929) (lf 2039929)) (lf 878304193193394216)))) (node (node (node (node (lf 2483101701) (lf 878301994572759086) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 864793389479493690) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 909835989198389318) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 7453376416366379712562) (lf 16980599019) (lf 16980599019))) (node (node (lf 9530605704) (lf 1135020368882270286) (lf 9530605704) (lf 9530605704)) (node (lf 11511308769138242404392) (lf 1004384089891045384) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778331) (lf 846751500763267080) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 1044950569519480914) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 1134992876326420508) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 1004403881905946644) (lf 516151) (lf 516151)) (node (lf 62129453998121) (lf 1098959680723877908) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)) (node (node (lf 88859811084653856798556166) (lf 8855364989270316662824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614413) (lf 105014769352746) (lf 614413) (lf 614413)) (node (lf 7852679219) (lf 1098999263142838308) (lf 7852679219) (lf 7852679219)) (lf 3408249))) (node (node (node (lf 11208351879) (lf 107214598111286) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 7822347334334842257472) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 1044957722653294666) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672121417788) (lf 8560181064089500958776) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161240211) (lf 131954482479200) (lf 14161240211) (lf 14161240211)) (node (lf 12953526441) (lf 1004417075240370184) (lf 12953526441) (lf 12953526441)) (node (lf 1892581) (lf 9002839845076273135624) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 121506572230805) (lf 9150666010240467468316) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922748) (lf 105014500835364) (lf 140750441922748) (lf 140750441922748)) (node (lf 1117024664621449384) (lf 9002920916466635718676) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359055)) (node (node (lf 31339370061863) (lf 1134999473396383784) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297862) (lf 122608163455024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676557187077582389332) (lf 8117504232420335550502) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3441023))) (node (node (node (lf 2885787659) (lf 981891933633462330) (lf 2885787659) (lf 2885787659)) (node (lf 16443220147) (lf 9298276011418640646208) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029609626) (lf 1044956072647655516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 7748569363040101335100) (lf 2105567) (lf 2105567))) (node (node (lf 1745045) (lf 8855193845887406506012) (lf 1745045) (lf 1745045)) (node (lf 138001394393259) (lf 1004396184787566604) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 9003001974662858768392) (lf 7315726437) (lf 7315726437)) (lf 3244331)) (node (node (lf 1269903) (lf 7822239234749645635624) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 122609505796132) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 103358119936036) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 89464347826477860678582280) (lf 95663954657326) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16174948559) (lf 909832140035276850) (lf 16174948559) (lf 16174948559)) (node (lf 8121147507) (lf 909828284765110320) (lf 8121147507) (lf 8121147507)) (lf 963877533110681628))) (node (node (node (lf 1155205) (lf 113262784528456) (lf 1155205) (lf 1155205)) (node (lf 65424633258023) (lf 9298276022413756923988) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 846751500763168776) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 936859780415881290) (lf 8658034801) (lf 8658034801))) (node (node (lf 1220745) (lf 7600896313666168111132) (lf 1220745) (lf 1220745)) (node (lf 12685107357) (lf 1044940126306500620) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 7674755338759085572108) (lf 6912794663) (lf 6912794663)) (lf 3326259)) (node (node (lf 1368227) (lf 7822284270745919422504) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 860290894061338662) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 1044938474622779428) (lf 62129856913457) (lf 62129856913457)) (lf 3244397)) (node (node (lf 10994736881380117200906) (lf 9298023804341949300790) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 1004418177973239864) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 945866977925742640) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107213658587176))))))
set_option maxRecDepth 524288 in
private def p24452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eec3b846a38f761a8a3abc7bb0ead1d3e3dd874e8e7f1eec39f47098f761c22380c7bb0e011e0e3c187948e271e0c38947078f061c1a388c79b0e211bbe3cd86ee8e0b1eb438246ed8f5a1bb2363c7ab0d8d1a663d586988e931eac3a446578f82195a3bbc7bd0cad1dd63e186568ee71efc32b47718f72195a25ec77309791dbe3b884bc8d8f1dbc25e46c58eee12f2361c7750979056e363815a8d5b1b140ad46a38d86056a033c6ad00cd002e351800a8d3f1a7c00546998d32002a16bc31d05ad0b3e18e82ce85a70c7416942d5863a0b52215c4a1085510be250842e885b12842164431894210c21d8c4a307610ed625183b4895f127425744ab893a12aa256c49d09593d860ba8f609e6305fc7984f3b83023cea794c3251e513cce1a38f329e0314447804ee98d123ba278bc5471e2d3bfe1a28efe9e0b16d47824ef3868a3bca73fc3451cfd3af61948ebc9d631234758422b865208aa1e3c4a9078d11662528458872b0d141ca438f868a0e3a1c6c34507190f0625483c0877f12a41df43c589520f12146c32705190a46193829085270c9c14943f9868e0fe20d8c17f036106b60bf81ac836705fc0d94401868e10021fdc34707f506ae0bf81aa86cf0d0c1b3443b894e10ea145c32705150a3e193828e84ab060c12a420b8302082a1b2c34306c90d861a1836086c70d0c1b14391868a0e421c9c34507250ffe1a383fe867b0c8c19e4461894a118222ec4a508b9116e252845a88bf129422f436986860da279cc2b11ec53cbe1a38f2e89b3136479c4ec7864e3b1a7b8c0a3007e06ba116c1ab0362142c11646db8f461b6a3aac76b0ea91c0e3d187029edf15bc2c842e584020b927b6c5c31ed70d4439587969ed302ac7a24f678d6a1e5a1b4c0470a220da2047c091011e00727b2c4cd002606ba7b1c3270bd603ac1474f61893a1a242574f5f85da3d6a7aec621091a192a1fec34707f93d6e23c8f3c9eb30ca40458ebc9e970474043816e8ea31a04250844707c61d5c3ac87bb0f661d843a884af02a610ba09ac68108f23d2c0b9876d026a1b0639186c09e7b05d479e4447821a186c1f18446896712742594f57894e110a7aac5070a753d4e2b5856909b53d4619380eb05153d3e0b98479093a1a0425785fd1e9b1d943d0c7a30f413d2e24e817308f212ba7a4c081029d260e4bf898107c6260a683c39d075a341a6a4cd4908163a727a3c65b0cc6191a7a2c0271e87032466bccd706a10ff62da83fc9e831a343244e15967a102c62e4d1f9a3e102c70a43fd81820ff279fc48308ea24ea79ec49d0d1212bc77783369e770d142a884da9e73133400981b085cf0c941734f3782ba0412371c7150dc53cd60b481049e6702dc1ff4f31807606c2797c4a5094e0fe2796c50f0a1619ca122c17d04893cae1a380b707f93ca631182e69e4f3c9c68884051a253c9e208840b1b293c961a383fc8efb1df4354c75f0d513c8e07582909e430d0c28283649e3f05fc28381ac9e3b0c8c186833c85d30c941744f1b864a188c1744d0d81020282117c329045d0cee191833a8aef138429345738aee15cc26d4d039a063c6c1ce8d0c9e370e6c6814f1986f213841a84d039a0a0ea46814f1782f601940ff472b8ebe1caa78ac0ad004a10347628ee59d82032235ac75f0d69335e39686b78e2a1ada3b4ccd70812337a35dc68905da05c4086831d0ec21d8c3b487bb0f661dac38486bb0e3e3b9409a8ea7047e030c14a826e9bfb14446fe4f138d1e1932788c08b01410c4e1898f0f8d1e0cfa786c67d06693c2e30e868b0ce53c261a184a9094e0da2783c06503f91bd63d586f49e0b03042004f038d4a1c9a774c31b1dd13c061438dfc9dff01bc1c746e58f761b9277ec49d096204cc77dc7630c3f1ecc35d461d8c3e187426d4eaf8116028a0d7c17f035d39fe03783909bfb05fc7574d0b9c1a0e746fe4cff99fe0e7c1ce8d0a99ff39fc1d68cfe9df315341c8838d002e189426d434186460d0277bc10b08913bd62b082330b150f0e254809507853bce03783929de312740ba8ee909623bbe38f8eed8ed61da2775c31f052e3ba60ba83389dcf00b4058801c9dcb186c08682d29dc70c9431585690ce5062e271818a9dc313fc01c835c9dbf01d426784cd0992082c08b801c9dbb06ec76dc1891db3014476bc6cb0d4b1eb43524ed58ade1652769c03500a53b4609184989d9f05dc364818a9d9b188c3394ecb83aa0622209c635082617120c6c17703191dfe3cd877e9d9318dc2e24ec78be603dc1474ec589da0632761c17302b612bc36187bb0ec13b0636786b38f061aca75fc56d0b293af62b7822e9d77181430686728b330d1475d45938b2619742cc4ebb8aa201e41c845a989b615ec2d48672816302cc058816e878715e41e14eb9865208b2328c4a90af20f1a327c64f0cb219423bdc0eb0552041239ec4a907851cce3af87328e5f1eac39e469b8d361cba36ec7ab0db91cc6076816e8df713dc1ad469d8d3a1dea350c6a10df51be634e873084530ca411446d58f561b5236fc6f90f361b7a75bc0f101ea007275ac0f301de0072759c0e901ce007219fc323067d3ac6310811508b93abe02381b0866f0c6c19b4ead8cbe19741a18345078d3aae0bf8013099a06ca0c4c177031129861ec83db079e2982754c03f008605ba753c1750669) (q (ReplayFast.packedGroup 6 0x181c2ed85ab08162e32832cb3f04f600940c686d10d6a41740645027a04e417605680ab171a17e45bb504f967e288613d8025031a1b4435a8a2116ee02ac20a9027967e2a4601280c894432cfc13d85f90f462e322fcc325064e159606085b504a909ee59f8a91064a0c64193832906462c3c82e82eb04c609a412e8b7b17362ddc276859f172e413c18b83150bf22b641068b7516e6072c0c386cf0f06409c51089ff13ba245c2e085c505960b3413d85650906418e35c8138a04f2cfc587905d04d22e6c276826316f62dd40e581870d9a1bbc5cb8559047917e6587807b01fe41422b2c4ed02ee17e414d8771030e15948135061864a0c9c05a82550b6a2e3413084091735417e07f8aa4a09f15148278b72a0bb2e5c1928329042e0844036820b0dbf15441ce8b868003000400181ff0dbe091a82dc3df0145416614c9052a0af091437e90558d6a0322829c0c91ece170a828c16b013d413e19283290a82150c1058079170d41361638246a087410c0c4504b81923b040c55049804a411e0648ec1031115de1b684f70aed41162198f2aa087170c3c186cea0830c9c194903f807606aa761c3df1d8540f618e86190ee10fde265836507ed08ae0c0817f04550fde1fb843a85af216444b861b021a0b5a7edc695057d16ce2d98fda8c7f186431f503b804a061281cc5e10bf93f760428fdca06f196c3348590a06b007c0e884ed1db53bf633d8efca067021c044801ca0630444087902f80b2015400e45f18be20a4a816c46707020f3473e430f861e0cfa815c5e501ca0a12160c2c1203d37be23f8136998f360466381cd1bdd40a615a9010a04f1b4c362502586de37da32bc78b0cad408e0e88d66a0430adc80fc6930681407680e901f1aea07346f2501f83b607546ae501d993a32ec0e78c7ca0370c247ec50198176007280bceb5003a092c1475015849e0b9a773c06d03023b9a809c173021611ac7c0cf81095d4046184833aa01f146c4dd500d81ee10ea805c5e10bfd3a26681839f075a3a2205dc0bf017605ba49bc47b08fa119c49b5009878e0f82803c47b08fa11d44984f0f861a3c3a7c1c11305fe051a78dc579012a0f1229fc1751f0514f629e84bf0a7d03760898f1a81a7034c06e801c9ff715e47fd50058c2e18fa801c47b090e24ea800c0ef05153ffe3a287669dfb12bc77e863c9e0f19ec7834ffd868e0d1422d4ffb812a08ba7fcc11302953f0e7e187429fef04640b74ff582be117a7f9c1a3045608a4334816505213c6604a8f189fe3057c0514fef810e02827f6c7590ec50cde19b8feb826e3fa635f871e9f773eec1a84fe78d1a3b52067c0cf028d3c6e1008f1a8d3f1a8434f4fe583ea3f260848fc89fc7043c088801c9f930bc47e447418eb21d027f0c65b0cc619327efc3811fbb159c1d94fdb8b5e19ca7ecc695067d088e2b382229faf149c7eac69d0d950ba608982e89fa7042417681369fa30bcc33e83369f9f1cdc1be4fcd88fe19ec25842e984023e7c33282e89f9704247e4c61905a93f1e0ba868909651cc625387309f8b1ce43b340d581aa033c00e4fc38ea610c27e0c1091f7f04dc30f876309593ef60c48fbb8da61cb27dcc05b1f4e3ede0b281049f6b186c1c084489f6702141da4fb18c5a118215fc2bf06813ebe03f807d00393eb61aa8fab8bca3ea607284309f4f016c04f4fa581d60a3a7d1c08901453e860458f9f84023ae27cecf790b113e462ac8679090e042c30b83810c7e3e442244f9b8416084a686c08b1a193e6601d81ae9e0f3c1c2584f978a0e06ba7cac11508bd3e4e28883669f231cec3db4f779eee16227c7c11f0c5a117a7c6c17309613e1e0b88f869f173e0c7c4c71f1dda12ca7c3c687066d3e160458eb89f071a2419b4f819df604da791c08b1e453dfe77784b09efb13c429d4f7b8f16162a7bcc7210f213dde7b184b29eeb03ec0b74f7386aa0df27b1ceed0f1d3d2e04582011e4715bc75c4f198af23ae278ac56704493c3603d82129e0f18fc77ec7950ec53be60e48d669def1c7c7768f609de31cac36146e38dc61b12775c7710ec13b7600586c29d9f030c0824ec582b61dd2761c56d07893a9e2758f6c8f1b185c3c6470f8e1e1db2272c63d09ca18fa3e1c4eb1d9d1aee23586ba8f831274761422d82fe08b23a8c5e10ea11efe1938f228f7b05cc77e47bb803e3b72209c4e508251ee62768ec88f670c6c77842e5864a0b923d8c4a51e95111e24f84468f5b008478c47ab86363c323d1c1771e291e6e2a38f068f1b127c77b476b804a3b120c5c17703151d7e3448eea8ebb0d1477c424382fa090a0c2c17703090ce618d833884470c8411141fb82f607ea0ffc17b03fd07f60bd81fc896312742584285863e0a120d0c179034106760bc819c833f05e40cf419b82f2066a112c32104490a0e18f828285030c7c14042d1863a0b42113c321044d061e0bb818683f305ec0fc424782fa091a391c31b1d4d0cd618d833486670c6c1994449893e11221d9c4a307651c8639187208e1f1c8c38746eb8e461baa0adc76b02b51afe3b586be8e8f1dac3a3473b8ed61d7238ac76b0e751b4e38a86d28d571c5435546ff8e2a1bfa005c75f00151d2e3af874a80cf1e34033478b8f1a1e2a3a2c78d0e891ce63c687388ea71e8c3a947378f461cda3cac7b30f611d663d987588ee3) (ReplayFast.packedGroup 6 0x2c2c205802706a21c9c34e85250b022d121abc1770052062c36486d10d963ccc34d872b0d3a0e741a885250ede15541c885230d8e0ebc1f28356a0bb16dc193832917b62d245f6802920ba06ac0da818b036a13dc365869d0a4a16045db505d805200ec55681d516f53f561058210983f16dc1b6837916aa2f6c6198c2f073a097c3b78b879722084259ac325064e2da46358beb005217e42d6825504c231540538b3508160be237dc6fb156f2adc5c38ac6971301b41054b878b6e30b41b7803516d200a45e781cd1db52c3e1d7835a956f319c1d683a515fe1de604e8c4c8df72e1c3bc85b7064e0ca401486fb159231b4617904100760db40da81b3097e1324265818b0da21b2c395869d06a215dc20185f70bb62c3c55b864504212c3e192832904160c5c0368216956f199c33083170c991bee0148fd70b6e0e743b78b910df615145549041173e16045d2836d036a2c3c0c646fb873a1dbc37c859b0b4e1bea3b7c0291fae16dc55d8c1f20820db40da8b888df70c9c1948523036a06ac0d69041001a1324560839308960ea45624523805216dc19383290a462adc560836d03121b44395835107520eb42018ac51faa2a62291c0291fae16dc1938329007606cc25f84c903121b34365877f0d3a148c2c08bc907520eb45e686df15c1148e29285230ab60db42fb862f1866309420c85da8df30e740148fd702fa1dbc36286f90da61bec0da818a8df716dc1938329035606b48208031001a132455b8abb07220db41d786fa9faf16dc193832909ea13dc0d9803b156d1de65c385b7064e0ca45508b5516de2dac1b69041007613dc0da8b450366160426585250ef23f5c822c39d16b13f5e0be8b91168615147eb86c6970f05f42db8325064e0ca45c381b503aa06ac0d68b5516de2dac018800d0992132c27a837904162d0c2a2839d16b20e441d786fb0df23f5c3b74b878b6e2e1c8228b55185e412e1bc80290b6e062436886cb0d521a7482585811781412e19383290a4a13d40d9803100a541165c18b6b073a2d6427b817d17222d0c2a28b770d86166c7ebc5a71fae2d82813c72d0d56014a7ebc32706520ea41d68b6515aa10747eac44b00de0ffc1c9800f099206ca5bbc02106e600d45bb4f3380422e5a5cdc01f16fd2e5e1b980351db12e5600f86c903152e461928329171b154403c820a971306243658bc50d3a16042924b8798662dbc5c1c02916f70de45bd4b7f8e5a1b4c0c54b7b806a3b6a5bbc6a900a52dce00f818a967f13dc34d86c70df6151c2a283af07223102587cfd50a492b6635a80ca954b132c12a4a2189c63f5c0c545c18156412a2dbc3270652149e288804703650fae012904a84f70c9c194838d071e132400681b284cf099c5c883a9172d099e1338b89074a2e5a133c527161e2cfc2778029031a1b44395827b1706099c510835084cf099c5ca8527161e09ec83083eb0a4e2c3c1338b9504f6108c2db85c094430dbc82f45c182ce19b45c6843b0812110c3038b9a8b6f149c58784231e662b642258b8687d7149c58784230cce19b41f585b715b22e1c225906487d7059c33685ab0c0e10ec221427b8a4e2c3c13d841f167e00a4277818d0d9e1e0c82284330b3616ac2218b9b0bee035c2e0427b84ce2e54333816107d63c841db8b8708c209ea1f5c527161e099c5ca8505171a2cfc01484ef031a1b243a4866702c20034510846120ba0fac2048b9b04d20842510c27b170e0edc1c743eb864a0c9c1db836506c200340078429071e0e4422284d107d609540578b7684f7149c58784230926050451042678a4e2c3c13d8b3f0cce05842718aa5171a108c014818d0d921b4436586f50e561a7481384091736099c134826116f62dfc5bb81d3015e169c1238245058e0a645b9857717064174230906581ae124a82ec3b70b31409e2938b0f0f5a417a552cb3f09c6149c5878029031a1b2434d841f016e2a9456c8b8708963ccc1fd84d1085210cc1c68b83075e13dc1ab4aa58a4e2c3c1b6837917062a9482284cb204d2b661ce8b9694430e7c56c45279442149c20a8b9a8dbf112c77945279442149c2088b908a4f2884201905d167e009413d86df0d921b4437a86b5018a4194293826504b6182c5bf8b7705da091c2cd906d0bb5419682e8b3f004a1b7c36886b5018a048c2ea8a210806126a813c36d170610cc5bac03d06cd149e5bd86df0d961a74510840301862cfc277840b171a16ac2fc826b0c8a419c2ed8b950bee074c2bb8b8308663c94007836709ea0d242934a21a0ba2cfc0128ee50dbf2cfc01284ef03190be6772818c84f709ec5cd8b3f05f22e542718a2084f709ec5bf82f9172a2cfc3388661064609945bd81d3172e16445ba81eb0b02261a2e0c5c10c5e126a13dc2eb042e409c5bb8325065209ec1638b7300da082c36f8b9684f709ec06182eb204e09ac59f82f9172a0c9419182b9020641944b550278bf22e3459f82f9172a138c13d8025031a1b442059026a0d71b3c3c185c0a0cb0754552504f82ce041217ccb3f05f213a45cb42f9967e09ec012818d0da21b3c389904f17364194813906b20da0be418b8b7ea0db100c091906d16fe04b45c88b97073a102c5c38b8d20df112c249506d8c8a120c5c850278d6a409a832c62f20ca41ae13d904f20ce2e6a834c6070b56176a833c40309e2))) (q (ReplayFast.packedGroup 6 0x1b3c3c187b904ae2c8259fc1e1036e2c540f081b7167e2f5412d8bb8967f07840db80290bf2063459acbc9165710340568ee4961f06e48234add8b0608f2026c03300992b1e206859d1d911c1e12f821083df062c0f742a384360cb411c41ef84b2078401481ef0f321b4c0c4827b836e06e45dc41ef81fe07ba133c32506522e220f7c02904ba0964336859b04c217e4563818903de1b3c383826704f62b742048c1505460cb45e44add80522b1c0c486cf0e0e3074151832d17a909ee56381e1031e170c60e81e9064631b45ea83a9065a3194211897e84cf0964336859b047e099c13d85c2958f07840dc81bb156107be2fb825d04b219b4261859b099609842fc8add03c2063c1928c5518d630640f784090b8a2b1c06f82ef12dd2b760f0818f06ad2b1e19180df12fd0d5e0f4853a84f709642fc823f04ce10245fe418b8bf207840de802904f60984336859b04b2062c36886cf0d521e0c07f835700660de4029435795822b341ab8ac58812170a13dc02903c206f42fc827b165e2b4456384091676096c0c586cb0d3a2b7454e8ac503c213e4292809d1656161458a4add82ce012c0824ac7805207840de8ac7153a2dfc3d64ac7805207840de818b0da21cac1a88ac586ea02745954ab5805207840de818b0d9e1e0c2e185fb02062c7213dc02903c206f42fc8325064e062c36886cf0d6a1cac3c1827b082a1eb437c8ac1020603245fe80a70bf609542cd85c284f700a40f081bd03161b4435a85f904f61cce3998af68edf2ad412a427b805207840de818b0bf21dbc62d825b17fa2b14560803306f209ea562c6cb0d3a078427c8ac50a4a0274624858517912b161ba809d18912ad605380c88edf1b4435a8733815a102c064437189ee0dc2392c0510efa14921b8c3710b0a14922dbcadd17222bca291c4f70a49099e604826117ad078613383270652078478f81e50ede148c39985b70d4f00a40108aa08b6f1c945a28b6f04d22d44196832706523c7c0f2850703662a842db8b5506de00c40da80510d4e1bbc19383291e3e13c45a28507036a2b12392c4ef064e0ca428381b300623c7c0da81e50b6e062436886a9156a2f043928aaa956b13bc19383291e3e06d40c486d10d520c9c1948507036600c478f81b5009a1b3437783270652141c78f81b503ca2b342788269156a0cb4562c6070a6e15f411e4abb97222aec1ce8ac8956f134410545ad815a0c9419385f904aa16b462d47c384d609c4278864520d11de605580ad169217e45b04523864e0ca428381b300623c7c0da81e50b6e148c275877916aa2a84585836f004210547698f0306a11de6275802903121b4435486b5009a2a7420a80c9015602b455685f91581148e3b783270652141c0d980311e3e06d40f285b70ef21f0c2078b65158a148c61447c389d61f0c507836f18520ea461747c3958a0ea456447798b720c9c1948507036600c478f81b503c607942db86670cc21de43e181410846126c552c3170c912a660c48a718da21aa40264a0f8042283a3e1c4eb0f862d54550802106de283e81383508f8713ac01481890da21aa402687c28ef31de482847c395320eb456447798812100c2dc814109360c5c13685f916c22b042918c248edf0c9c1948507036600c478f81b503c607942db8b4d15622fd4277802906de3b6a399c32706523c7c0f181e5209d07860f084e109de2da20f0c1e104cd1c961b780528df302b4064466d864a0c9c2ddc0b504a915de0808b4c8aaf0a5c507455584d22dba291c36f20690e0e20a8f6886b700a41ad818886af2b342fd8ab084f700940e88eda83c30d5c2db85550b3e2adc0f08b55185e09ec0ea904a84f716dc617839d0df21dbc2a28b911749078655b852316d600a413d8ac9208207840da8c05031217ec1adc6cb0d3a15da13dc02906da13dc2cf817d006a07545ca8b9b0d361b1c1a8835b081e10241d7838318c2315c620844b04f5148e55b836d09ee167c0be8325064e0ca42918557154200d42dd81b5035606b400684c904162d0c2a2839d0d862d643998b0f072116ee27b817d073a2d645c88b430a8a2ddc36145578b7219c4330866d208207842c88b45169a184c2c085fb14e1148e2cf8325064e0ca429181b503aa06ac0d690410df20034264854504162aa22aac3570b6e155c6168b6918ce2fac01485f90aaa31540da840903121b443958351075a0dbc1b58aff0ef22b1a2abc5b70b762d545ed8c2f02ee00a42fc8555184a06d42ce840903121b2436886cf0e561e0c3d685c51fae155c36345bb86da41742fc8555036a16ec5b58c570052102437dcfbb031116ee2aa81b50bf20db427b8325064e0ca42918b610b3a10242dd81b30992132c12a8015016a082c5858b43004e05ec2a28ef106a116ee1b68325064e0ca4018800d001e00ec12a8aa109a21eb41058725168605ec59f4555864a0c9c19481ab035a003c5524523805205dc1b684f703121f0c36886cb0e561a741a885770a4a16ec2aa86c686af16dc192832706521bec59a8c1f20ba0d5c007803b04aa132c2d681ad18662b345b781b517050d5e82e8325064e0ca40d984cb04aa02d40d581b50bf216dc82f835716aa30942918b22a0bf2dac62b8b370a4700a40c5840b1f750d5e1928327065206cc2658255016a005427a84c9035606d42fc835716c2) (q (ReplayFast.packedGroup 6 0x1b4413f819104361ad44b780cb0576049c0b38a2883170784192832903162c4c16389cd0327086c58a41678d0617fc19c80578e421ea2000c04d15aa000402b81670aee2c2a0b3cb51169a2d240b080c30156009c13981670246052c15e80c50d5e1ac437a8199032610741298b611686169c82641998e2218bc5b5863916860b1c17b419383322dac27380ab03c205e416385450326176c26084f116d213e40e485a716c21b7c82241c9848e1bfc3624193804e02ac2cd85ab048e2d8437e840b15b1059e2dc8b51169a182c1518b4d03c20c941938329058e059c47288f303220ae44674167858e2d340f08325064e0ca41918127024a059c4e289cb139e09fc34182b9020617fc4a38aa10f520704390833882cf2d3454781e1064a0c9c191821b043e056c4f789f50d060ae4081833912ae2a8438d81c90f42180a0adc1e1063209f40c8815b0e3e0ae4192832312d625dc341833880af01340008b4d15aa2d240f0817900ae059c5b085a7015e098c1328b0b16de009c275820d16d62d0c2a281930e9a1b141f684f509fe0e941ce842916aa2d745ac83b706c1059e02b826304ca2c2c5b7859f09d6009c56a81e102f208345b58b430a8a059c2098b6503261b1427f83a5073a2d545ae8b59076e01bc225838e832702ac11c4167804e02ac82a879680af098c1328b0b082a2dba000cad502ce000402b8b61081610242aa8b0a80af00042018b4903c209e414a818f064e0ca402b8b0b08222d943e18b69041a16fa02bc29503c2063c1938329041a2d0c5a281bf043603fc0f48944800300045a481e104f20a54192832706462d44135819316c20d1c05b805706ae2d0a02bc02d052a07840c7832706460604036801d168a06fc196895900ae07a20c9c1e104f2169c05782450dee1c145a281bf065a0a7a000c5f70bf22d240f08279052a00045b785bd04da03fc55081c5062e07840c7832703d225a2000cb6b080618dc5b085a7015e10141228b650dfa1a840a086a9000209a45a88193058e06665a18267098213442ed4193864a0c9c19189ef13ee0bcc479400189ce07840bc8325064e0ca43228b510c722d0c2a282c7097a27140008199032603fc1a48053154118e65c890448c6f2dac20186670cc2058405b85ab07fe18dc5b2845f17222d0c31c82690c9918e6192832704d22d4431c82c713ed18de2d580b707fe2dac22590448bf3100c14a8b0b081610542088b6116de2d942fc864504d517e62d58b4903c209e414a818f064e0ca42ed87c309822da413385bf838e2d0c5a281eb043625121abcb45058e0cb44f7419b8156009c82b41679692059c0cd8b0b03c209e456a8b5d052a07840c78327013a2d140f481bf01be257a0b3cad501860a540b38357013a04121abcb5d03370e945b5404d8bf201345b0819b16de098412d825f16162d345a8840b04a62d0c1ab8b4503c20c94194832304360cb44e589d511ce0bc42eb89dc86af2d441298b4302c2052c5a681e106520c8c5a2821b065a10844ea419b809a066c151cb4304a72e44129419b809a066c5b542398d6e03220cdc04d0bf22d842ce82a315aa10240cd866d16160c941938255014e003c11c85c5004e07845638b5104ae2d345a281bf04360d5c35980c886af1bc4399425396b20e745b54239881216740f081790f261e0c36e874907da0fbc214844504723bcc5ac83570f3508e60f081790a82132425e836709fe2d520cdcb6b09a2099c5a185f916c210242ce81e10a8a066c0048779161609745a886370b8a1e4c36e835703f9066e26882671686151426184cb0bf22d84204859d03362c2c12e8b510c6e1be42df419b89a217e45b084090b3a08e43cb819b0b8908e62ce874a8337030c26882671686094c26b85f916c2060c0f081670c6e2d4412b8b4d168a086c11c819b0056041211cc267168615142ce805d03fa1d2c370419b83c2099c5a1821b037e009c204859d003a00c43a586d90de6066c82c82388b7f07840bc87810f2e1b0c2ad85bf09f215f42fb853716d11d2e20586f98e960fbc222839d1de62d621abc21b16890a8e02684e716d50136277804c83df00a40f7818884f7102c3038c5a83df09ec0f04005800a066a026c02903de17e40f08357037201345978ad105462cec204859d03121b3c3668b150f061bbc2e286f9041a2c4c59b821b0e67156411d46f9852a09d2151c1e1037200a412f818916421b343778b15054616b6589818b97222c9c1ce8b36809b07841ab81b90052062c2fc81890da21b3c36686b50d521e0c377804d0e661be42d6840b18b62b0404e8bc91892097c60a8c57065a2b722d6c5ad03c200a458745ad814e16b23b7c21b04751be62fc84150ede1be4560476f882a17e43b7859b0b8617dc3dc86f918a91dbe20a8325064e1dba3dcc09d0ce2198402d85950a791cce0f080290372062436886b50bf21cca1abc02903de062c2fc8b3f06ae2bdc5688ae916fe096c5834357805217e40f08b77172a0d5c5c3841503121b2436786d50f062dfc5608033166a095c62b8c150f720e7425c8c37033e2e4410d8baa970f096c636839d188a095c5c34357805207840c78c0317fa2ac42058b7f0066283c604836f09e22fd4303850506ad2e5604e810317f20e946024b7f965606225bbcb1d0bf22cbc12d8b3b0b3a10240148b370312) (ReplayFast.packedGroup 6 0x99427780290806065401481e102f22fb45f8876b16562f941d4841717d1020e0a28b32806f0914005c6f50d9100260048001009a0494568804d15ca020c0558a8b09de00a4093800b15d209940e48b06801707840bc832506320c9c194832304f206e44f889c713f60624165821b043e07dc18a83170da2002c47b8a11006e05c47e886a30e2d049e05584ef0052102c208841515ee2bec58385ab024e0994574412783c209e40dc81890d921b5437a872f048a090c25d84b9033a06840fb803100722bbc219836307f20ebc222844b07122bca092c1e1031e19c43308329041a04940938b191742102c208841517ca2fa45f8826517ae1f0c5f68bb703722fac2c881e6824f04940938411028b0ea459b4127824a056c0938193081610540a28c6518be314c27885ab0c0e0c5c2ed4145882a102c055815b09de00a40f08179028a06640c486c90dea07f462d827102062b34019869900ca41bc62241fd881607840c783270652191413281fd043607fc60181eb04f225120ffc415081602ac0f084f10f8609ec5fe85db04f2166c12241fd979e1f0c5e4419983c206dc0dc8bd504ca2ee20c9c1e11666001459d8193036e2c520c9c409165e13bc01481e1031207fc36484b709ea13fc3978b2308660d841b383af001e0fec222844b164e01941c4400589de00a40f08265031a2c7459b8b150d9209e40dc854504361b7436a800503f9049e0f081bd09f2049c0c98b33028a066458e81ff04ca2cea0ffc4ef005207840bc859f0812062459786c90d8e15042a386df164d06660f084f9037a13bc014827903121b2436a86f50342001c122859f0331064e0f084f9037a13bc014840f1676099458e827903121b2436a81930339049e0f081bd09de00a40558411082a062436486d503320514632826503c213e46008279024e06720ccc1e1037a13bc01481890d921bd436a86dd0da606620fdc171066d06660f084f90a260bac0bc86710cc216440cc81ff04ca31b45ea854504361b140fd8241033907fe33886610a2616440f0818f065230145dc81e783d6086c2c08952833307840c7832706460a5413c81eb048606744ac88cd12ca0b2c10d81710d0e0cda0adc20d03c2063c3388661064e2c4c2058411082a2eac5d68bb504ca1f0c5d18baf17622e7c2c881eb04f206e42c08964824b083401481e102b62e8458981ff041a2e8405584ef00520bac0f0818d17621b2436886cf0dea1ad43c180cb07522eb40cc8125176906662cf8245048e17142e1827904fe3f2c31986010f421c2a0adc19903c2056c1298beb03ce2ab40dd8329176e086c4a682b904e1079e5db81e1065206dc10d894d03ce09c2129c4ef005207840de81890da21cac3d68aad0473040c13841ff837a17020ccc15b033207e605584ef00520be20e4c02903c205e43b580ab1dc90666277802905d607840bc832506320ca45468b3b0b3e063459b8b150d9e1b4c2a2821b0f061b144e683150b8a13f427d82cb059a23a41d486330ee2418a0cbc4ef005207840de8fbd09de1eb455a8a9c832b02ac17c415b82b62fb40f0832706522f4410d89c704ca09e460240c5815e03120b3c4ef005206320adc265075204940f0832706522fa46008279138e049e10d8bcc824b0514322849a818b169c1f74009800201340048bd916422bb401484ef0156018c36886b501922c8420a8c1d081630542d58411182e306c01484ef00c61b2434d81e1073a30441d283490896304c77f83f9076e10a47708c0c80c707840c481b717790026000804d00122b94568802909de063436486d10d9e1b3435a877f04d62c0c37a86dd1516018c1ce85b6810716dc1ce8b0280cf07840bc83250652065c0ca86c50d32150402e820a80130004026800880c71c4c05581e1058e1514031824303f6064406240638156078418c82c70a8a07ec0ff824705ea0bdc121855b0442087c03185a10b4a1a1c093827d1d89002613582730012019c0fa821080cf2e845c88bdf073a2fb2004c02909de063436486f50dba16e403380830b5a0b1c09281fb03f212ec0048246824b064c0f04083805213bc0c686cf0e261b4435486b50d921bd436e81e1064a02ac205841101060b1c1218f17048e12ec2cd81fb03fe064410d821f00c60494305815b02ce03161928323018a0bcc15c896a82cf0ae44bc415b83c206440ca82950c5e0bdc1a483a5024e014c0ad8a89013a2a52092c1670c1604942ed41678982318462086df18ad049614a862f05ee049c54b815a810700a4277818d0d9a1dfc364869b024a2e4413385410992130426880830c1607845c88c4104ce130426484ef02ce0e5c627809d1576062e01987ba82cf059c63382b90a75059e1bc837515920274627408382ce18bc04141678ab60e742be8bc50c16160429b8c3c824b104420581e117562eb42d58bb106920e741d28ba7175202742258aa91dfe0fe401983af076e10a41ac8ba48107182c2ed406789de00a40c58167031a02ac0f0817906320c9c19483230d921b4435a80cb024e0494096819905da27ec4ea827d0482065c0ca86c70d3215041c2808304ce019c54986ac833307840bc832506320c9c194832313e2273450e827d032a064434c896f01060aec51486830f82289a0b3c0ab052a13bc01481e1064a0c9c1948323058e06344f889cd143a)))) (q (q (ReplayFast.packedGroup 6 0x13841a8872d0d5603fc7698aa2819302dc28980c507320324010802902ef03fc55140c9880a100c27080530192090434d82f90d8e05dc0be85aa85f30db402983e50b4e0d7401a826101fe2aba120c4a50d9206241bd8b66819313842a085430b5a2d6c0c48f3309f9031618c82f9016e03142018241004a138c205836d01922b0a062c4030632090417c84e3016e129c205810317fe074c062431985f2138c0bb8403018602dc02984a7094a12a420a8e15173a0d1c78283fb1e5e2fcc0538015001e132c2cd84d1072a311c18c824504ee06c40da80c5818a0d6a18cc6a1097a150c63742f985f210545b842f98816100c1208b6283ff138c064c1d51da61a943658eca816f02dc25384a9096d02de0ff80b70836032421483190c06007c0ea84e30a260be41cc84bb081a411a0ffc3190c06007c2718ecb08060c6430186d10e561eb205bc0c908520c6430181d509c6014c28983690aaa0e6405b81ff0c06007c0bb865f094e12942548425020216fc1a081f312fe269c4cd89a5031209a41f386c909ea1b1c1968541070e16b45e34369819210a420583190c06075425d83ea819303242bb841a8193129c25283471e0a03241b484150632180c0ea801f0b810da62898337073102de289855503fe0e6425384a50952100c05b84290a2e0da4202837b1855145e2898399080602dc214855503fe1294202837b172512ee05680ab097610a42da80c889eb129c25484f48a2b3b04548431985ee1454611831909921294254809d03fe0e341cf8c208a2b0bdc5ab82f7178616141e4805309c6073c0c386cb0d3a13ec29244bb894e129405380ad080210a218cc319097607fc27cc3ad186112ee18c84a509523bfc6108397013a308a25cc0ff073112d64dd83d1133d032625384a90191014e27b84f90a2e014c20184150816106c120842880a7145c27b84f900a612d425384a90972106c25d851506d23da412d8b788a2b145c25a805309ee13e425c841b09763da412d8bdc897713dc27c805306f2040c30144b98a2e009c25d84b50972145228bc0530a2604041cc45158a2a3db41a885171f79145625a84b90a2a146482144f5981e0da45c0437b8282124a064cbdd06d22de2029c0c906f6014a214c4a709522e3c1b48c2680a710a4029851304c20e62214c51308520e6406f82f8885303241bdc0c31e69032602982a309ee0bdc61380ff0852102c27a80ad096a032435986cf0e520d4428c81890975014e029842906f613d601284ba86f7014c21481690cd60a3c27b84f909ea197c2898f3505ee2e145ee8f31036a12ec2e084031eae184c120840b184d014e0b4866b051e13e427b85bf096a13d428984bb03a603fc301801f03121b44354860b170a014c1bd85f880a7014c01881f30361182e25384a906c1180e25384a915720da455345f986b2308a2dfc4a709522fdc1b48b7c83ff129c25481fe8b6f00a437d44bb894e12a425d45ab84c22d2a1cccb390aaa2b4c25284a90b560e641ac8b2c8b5b1294254806f072916ae77f8b288b4b2cc410f8b1a8b47050425285a18846124a2bbc4190481107620e82408013086c00445558aaa0b347864555875a0e7c62144fd81fe2af227dc37906da0dd461182f7157d107e20f80b6897713e427b84b796820da45ab444b82ea1a2477b83388853129c25484f909ee2c441b48b248837129c2548b9d06d230d217cc65f0cd60be2209c0ff15850fbe25284a91dfd0e262fe83858f421dca1acc66f0cbe12a42c883e086af3d3430042c782460b1a13ec27d187e0e746344337883602da18cc03d1e110be608086131ead0bde25384a903f90bd625384a509520e3c1c6801509a21002166c4a5095201e42a883948597191424b42c78c5e125a161c7a10c010a8e25384a5043d0a7e0648f670b89088e042822284ff09ec258427d894a12a477f8b01075a31a213dcf630b15094e7bd871c8487129c25280a7015a02ac57c8ae70b6a100205bc4a7094a02da120c5ab1e5d02de05b83fa843f0d1c78241ff95e20da456d41fd807a0d8a0fcc2c3068107de0238f9283df3d342ff41e786023ca20e4c68d1d9906861578290833f168c2d382d2833b188422c41998aa20e4a0cbc213042e0bf410541958606085a0c9c60f0ce5056e07e816e828b124408a849a824f0454230412583aa2dca062c5f70885020e14381b080cf175432440638be64032005c0af048e002c0c64009833e08ec37786d6800b00040268009000a09cc09284ef0052100c0338b2100c602ac36486d10e921ad406584030832108460a80c5182d019e01484ef031a1b4435a86c90da6049403384210105019e2eb86f508060ca419180ab019604b4210841918a6169c1238245058e0bc41768bad00ce2772092c4ef00522c645ec818d0da21ad40c9812d032900160048001009a049413884ef0052049c106814516320014589414582b605145f683a9032b10845f441938806032c056841917c9056e27781ee828b02ac01484031dc9031623980c4824f07845728ad115d202ac13c81b903121b2437a82450b4e106457b412580020024201804d024a2b940fc8ad0824b0004004804d041a0a542778029080607840bc831904ca049458c8a8d16262cdc59d85450b3e06340cb86c90d9e1b1c3c184fd09f617142e186310c661dc43ce8600824b) (q (ReplayFast.packedGroup 6 0x289e0d981e8942306cc0f84a0f81da110a506c4d30af527de08982ff04920b9a3d7c17f03060a323bbd03d0c320bc43d7863c8eb31d643bb49f5a06605ba4f8c5010a6d0e1e2ba838693df094417346a38cee16f42ff40e581ca1a8a4e7c11303cd0fc61f8845885670acc78e49cd85523e92126c24d1f49272e1b78d86938f06040bf8228897b12f40eb901c928f19ec4a349c5857207ca4c1c2ef0c3216f431e494788f612aa3a0c5770e8216aa479c46102ba10ea43dc085076b03941da4867879a0f5c51944b9879a12e2168c61905a121461e683d713190ed61aa85e507691fa620b84608fa7073c0db8c908f9f39241b68e388f831f046c881b71b811f0e7cc8f708ddb1bb436547c1839e070c6a947bb83b607040e68d56891b12347ca47b98d0212ca3d9c47b0c323bf207bc0f705251ec6230841709351eb61858fd8885f0394217479b9df612ba3cbc67b08ee12ba1dacfc307691e4e23f82f30d391c561e9867f0a36161c38a8f728f030a6431b41eb83460a9c0f5477d8d123dfc292477986aa1dce2f084308ed71a14259474d8d0a12aa2fcc67f0bf11d2e0ac83b48e930f8420d452387a21a6a028c03500a2148a3a1c3d314811cce170816e8bb31a142e084b289e71764279472f817a05ba396c5030b06371c10d8dd88e57131c26283508e53047c08b83fe8e4f007c5cb81248e4703dc14847158e2a1e3a389cce106de39e2380cdcd06de325a142c701050905460b882f30f5504ee05d83fe827304e40a8813a80cf199432e80668e2311fc2aa8efb02751c2e36f80470af211aa37dca7d14960a6450646f9930e0a644b246f783b206fc6ab46f5808606c2379c1d7037e31e2378cceb073e3632370c6331b1a0e6c6ce46df808e06ba36ecc790386321a36cca4307a2295225ac4b513291b56022843906cd1b2636a86c88daf10946a646d58b0a160c6a546c99a8616046a046c787c2028a362c6c70b061b12363cda10b0a364a362c5811b211b0e7e787428d6f0e746c146b388621d3c39a46b19f8a12ca356c79d0f521c04390828502a60cd2161c33505861c6a355c1750cd91a960b9866c8d470d54218469b82ea1a6a31cc6390d43059404f469d9ec23bbc292469b8d123e2429240518efa014234cc61b1dd519b61ab84b28343068c0d04639898212fc33883b9013e0fb4045857a8c6f178c3004633873a0ea46c5460f807a3c82305c57907c1180e7a684b28bf3161c30087a10f1108a604582288b831d9c3c585868b7f0eb41ce8ce68773057c04f4287877239fa041c4c3097e0a1c041800f04a913d617584f4881b007c206400b8b4e002a19bc465066d16b60b98dee87d705cc1f541c9864a07222d5c0851fbd0ba618182e88aef04347da44298d2a0d02079c0f30851068607581a081bb0c1406e455582e63f322a1c17b0f35149634487228a3302347614517894a3ac227acfd9010213d2281cdd30436370227ec15f014113d627a84fd10ce0bb43f444fd85de0bcc3e744f590a221ec17887d2897b40740e581d9190d12ee28085030ce512e62588fff076912de26684c50a6d0fde022836281e3003c07883f688d714241b24447808205ba214c1a7052107760eb81dd2045109620784151a8d106e20d837706f20dbc737441b883633541b68cc888370dd41b58cca88270de41b78dba881b06ec54c43ed895202340b743eb88d612ba1f2c3a9073a396a1c3c57109b50dee34487b286e3157c1da436980ee113c1c9435d8f6240bc1adc4a51fed0d467598104866f111c7f684ac863305c47e942cb8d02402a120c59f048904a63a483ec819302b482440c5933626a41ea89aa806f00dc09480c503a605da062c241019200dc05b84e1018a15541658ad717060be2062c0b706da13840628027015a0d4439686b70da6062419b42cb8a2612e2120c0370a26090418c82f9097209040648037016e0db427080c5004e02b41a8872d0d6e1b4c0c482ca863302dc27080210aaa2dec56b42f98aaa2a6a120c12903a60902165c0cb094a048c16582f882530c64132812885f32b5c0958b6682530324289831902020e6405680c505f200dc05b836d004e13841a8872d0d6e0cdc0e78ae302522efa19bcad702522d4a18ccb4f05f2073c5dd42f9806e0be42aa8aea85f3090401480b706da138428981010732031437d4241806e05de2aa8ad6825304a406540c9806e15dc2aa8af8806f02dc2bb803701920314013817717960db427083510e4e1a7402984a903b214941b8857d07c2312a0bbc0b7006e0324062857717fe05dc1208103158509061b684e1006a076c50741778aee2f2a064c4e10a260e6419b810116c62ffc01481d303123ccc2094037819202dc1b684e1006e06d40bb80c5004e0d4439686d303122db20bbc36d09c2144c1cc8b6d0052062436886a901fe3b4c5654037819202dc270865f094e1294289817707320404212826904c22db4603833d17de00a40e989830b4e02bc0c4835b053200da0bbc0c9016e0db427080c5004e0d4439686d316da06240e78bd28193144c0648101073202b428981010732009c05b836d09c203147a140c9819205dc0e981d9168d05de5dd81cf169d032605b836d09c2014c28980c902ee0e6401383510e5a1c9c369869d0a4a16040c48b4682ef0db427085b7048200840bb424186da) (ReplayFast.packedGroup 6 0x24b479689411f5d2d462bc8575141a2d42518c3430a122d4c235801115c628c42d44b538a120d0c2bc8b5195c616a25a3cb4716862d261de83e094ab11f4444c1731f7d2206075810490d7295411989d690ab26ec11a89508faf1f5c42a88790466209242ac237046220d23ebc8170fde08d43fd413b8ce219a42218aef0e620d1c09d811f070e2154440888910d63d7c3eb4a6194c2124a5a3cb4719460de47054b4786ea0ddc654440d806610325a1cb4319520db46504b4386f240925a0c94b12f608d44ca4aef888603b421d40678ada0d0c23580110cca197432480670b963d4a530ca6108851be637c89c0952f15c47798a1494c732d41bc8e48927f0f34531464790220f7440a45b583062bba15fc027082a3a9a060c5b5018107b615f856f0ad21974332831715ae01f410886490302082c3238a971d56016c03e856f03d207b412d858d1fe224fa59fc36f1be12a964328861107a0a641bd42bf8cca197455282be967737741b78c9c966f37e41b78caa857f016c15f857915350afe02d82be966b2cd41ba836b1bed2cd66f8836d1c152a962e78aa4966705cc7e042538d0e094c7c34b2f82e22b92530c6710e6223ce22688f2941f283c082476b86ea1f3a13dc76b0a3609ea3a1ca6114d504ee338866f02751b6636c83dd0e852cae1aa8ddc86731a1c19c4b278bc60a0a2c4c6870b112c8e2048d1a96433e247744b1d8d0a3dda58dc17516331a247c54a2f8cba19a449ec5cf0c2510ae2f0842a920724f417782f3120524f651782ed12792c56100830504212afe55f8254962709541394aed84020bf41084ab987c2343253fc3170cca1974324864d1462175c1a38aec94630c5c2b9c6650cba192457185cb0ae51c3e2aa870f1f9127c68018f3f14fd250e08c89f0920f250c17782f3120d250e4a182ed1461180e1cf8e428a971a0430182ca80e319c4337854b04162ae4038816e88ef16f423b8efc961f125c585cd0307563a2254bc2a7152d2c1e3848fe49607156431f4b019712084257dce35073a38b2568c68315a11d66236875895ef05d42594af38f2a18ea577cabf00392bb623084928c8f19943238ae31ea50d5e3408356818303041ff4aeb86de32fa574c0d702092b9e18a80d704e918c63b886310bf92a9e18c8fe9154d2a5e332866905fa092454b82e695cb178c14c82c295c70c5c03346ab8d061aaa352c68107a21a922d4c6710cca19bc32e8669062e084432481810b960e1c2a585a895bb0d7c0244ad98d7e04e2067c315019d2ad655a83cd07ae21fa479c6650cd223ca113c085044d2b5e18b821695a319dc52c4acb8182018a55fc6710cde02e43974abb862a085a55cc0750f651ac6358837c8083016c020457b899e13542bd4aa78d060cd2506c34314192a864888a1f05e2296247ec2ef11f9297e2ac8ea493e327c42304a0d868a283450ac08d078127d6340868314a90b0e34182c293e3117c1f9849a92830224024493f8cca083417387b29273007c76d4185803e3b640c2493580862a82496c665042240543d9490588fa119c49a40f381e6405a3d9c54b041503c60788910857f199432e8317057e08440338649030227c42e58abb00260e1a395c081013d1c462848360857f0c5c15f854b0421191e18b85cb1e8118e60c08212857f15ec56582be8bb32afc53542bf8a1607b2020c72b008218e403e807f010201ec32e82bf0ce21994337855d0cd2271428989f1096e2b2c26084c3098e13c4759808d07da2a9c22180a31572041c21d83c903c602ec0828faf07fe030c0d3811f089a082c323821105d6176452f893f02e204c430f87630e2208d43b589e88e232a0c3888a868bb327d43d98235120a23ac47881750ab21762482c68302e204c435e861f0f421d8c3c0876b13911ece50a8939128224b448281750b7a1eca50ac68302e204c435e861f0f421d8c3c084b3142927d6568867f13ea2b5451b49f58e8e27d256ac34914912b464898a5514ba2b360b98710927f23bc11a893e81e303c449c4acb8ce21994337865d097627c4260857a8e57010431c807d00fe0ae439589c49527041c3de472b93e2037c3954a5f94b6297c52b89150d0a11ec3de40f1846a23aa020c63915260ae403e856d0ad601fc0f981e90b1a14c40bf80a302be059402080f108852ad644c83cb11152a4e55a80a302ca0ae45494ac98bc6015a55cc6710cde19a4024843b068e406231ccfa701122ae431c89f1157528362668a0c957719c4332866f0cba2aea550c6710cca19bc32e8aa0958f15241c84ac1811a0f8255fc23513bd2aee0f981ed055e2a8255cc0a5156b16344e240f18cd203c2557c06b00d205ba3a5c103068101060208364886317841aa874b08612ab62908986954f02341de80a295433cb40d94a9d88f21a72546ceb3151a007254dc08b0d8d2a5e0ae828e90cf219c52083cb146d27d64868349121103c621d834701e11ee6433887481e315b4338866f0cd23d4c75b80f113e91a6624e869907d51e6e23f879b0b591d1e23e87bc86af1ee42f083568e3f1d1c38f4a9187a20d5454884b2952b140429c4a9381be0412548cfff1f652a3e0088364876b02141e883b4951b03440824a8b82fe07a2544c5130f010936154824c80af05c417987ab00ae1a8a3acc4a30aee186c3ac4a3382ca028a514c1650141))) (q (ReplayFast.packedGroup 6 0x3060608062977702bc5dd4bfd874e0eb474a4bf98cd22984148412d846204b2301c60319f60e5c67c4603874e180a5fac4cf098e14da5a9c4e116a52fc626484c10a6d1cbe759903102dd03be19380ef0e5e2fbe2f5828e97db3f8c0a34beb9ea6164243dc16b014201ec07f80048fa7181c7be466d8ace21ea142c6810a420a6c0c886370cda1e740a98284825b0a5c0c88da6825704ac671812d19d905e60bc87d297cb129c2548bd695fb2bf425284a91dfe30ec1ce8c6295fb2bf41d68c628a870f6c2a14bdf8d2a16425eec6df012a14420a6c08102992f6e0b98f8097af14141b0411d823a2f5a037c02b00dd01ce039839097b30c540a547b585321ed43d086a280af0a6402b462d823e18b41734bd7823200725eac16508752f4e0af8460979b18842304bcb877e0f043328ff49793047c7d84bc5811a1cf2312c6250c52136a1e2c08d07892efe03b839280df01bc00e406d80da00725dec40316ad2eee2d382448efb1a3c19e45438d0a12c20bdc17b0a8506660ba877c80f301e40cc4bb781da0d740514bb587be022c75e8511808e14425d8c52f0a52136a5d6cea90365272e5d68379139514462888364975b321c1b68c808bdb1324260853a8b6317b433985b108752eae2048d94974f141c0d84ba58d223b52590c0851e2917a6343817507ba2c822f3c5e90bce136a5d1c2eb04e92e8634585cf1eb927e615887be856f0adc19e46558a6a07ca0fdc6550b15074e11882f303f506f60de89f903a6071c6a74b9f9356263a5cdc50d0ce52e5e1b0804895d72bac720471183ee08bc2bc871084572d0c3fe408f84560074047803b045d2e0659184150dad2a860db81cb1b69053e06b814e951f133c54741bd9bca06f46ae446f88de16f46a44a5d86f2329a4d5c9ad0a3626aa517ce0f08163472506c6650cb2164213dc67f07ba09ea502c5cf062e193a392c6830c3b05d459044f78cca19642ca40cd8a5e14a430e4037806e09f2064c6871f3a0cca063c4ef08160322001c0cd0006031a26fc0350b02137c0ed84f706e61c9213fc68502e609fa465c8cb11be08d446848cf85de233a097c145028e126a095c12b025e34624d3c96d11a60bb44bd490391a2262c178896a8dc71b8c4d78469134d236e4818aa090ab1a1433d8a5c8dc711e446d45738dc62152280ce1706da37d2033c06715ad07b6759835c80cf019c04e807d03da0c5c2808b83012e2e0402c805501fe15cc50685b504d515ce5c081ed062e140432e86650c92175c5178669140a15ca5cac0d72062051a3e7ccf1073e380a1b5c7cf0ed60dac71f4b93837e07646e04b8f92aa08d44c4475188ca1d4253fc4ef14fd2b463408ad093eb19fc4fa42b38d1e0aca2f7c5671f6509362f7824c891b188424647238be61c8a36fc5110dbd0a1e2a48286940b0d1c2d4c34315dd1406332865d0a0216a432445d59bca0db46ee45a98baa16a24fccdaf0372359a4a2c9450e17281414d829d13f1142e285870a940b281414b8a3a837b06f46d34b7b99fe0e945bd4b879c9236cc0de8d6e970b2e141d283ad19f52e1672583a719f92e0e04e85929703040c0334b7f813a085a5bec8b111720f8c4534b7b874e0e5c6824b73932a0f6c4c947c18f822dca5a0c0bd0241278601e846a93a32d044e889e1046228e24e8c233046e27425bcc3d9137529ce1ec83d7079629ca530c03b14c129de239847d14ed2dde03b845302412c8e750840b1a9924b6591892d1a2d2c8e20484151a21171e2758027082a3dac2e345cb8b962c8c68f49e5846208dc4f24b739ac6382c0de8daa80cf019c56b4b6f862e3d024afc29912bd0ce60b8833892e3042c084897096d32da450bc297053a285a5b5c173122927ce045809e8ae70c5c2b949e78a1606b2435c8f905da27ca371c86b046208dc4f345438a8e1b8c2a146dd90c60bb43f245c58dba17124b2c95705da23324a2c97b132e0a644ad485590aa26122c4c959128a08d44b243398b120ce22e0c6850b8212c20e8cb6b1aee07446444b6b96d607440dc8c9296d732f40dd8db683a307440e28d5896d3295c14d89fc96cf26144b1829913792d960ba817311a129f6290851f14f92d86776874c8b133de42c44b5d881e101466c48db88ca236a3e9c0391db91eee0c082108dbb1eec3e986dc96b325344bf823513552d5e0b384ef00523eea5aac0ad09d610247a24b5389d6368a0c2c1cd03092d4669584091a452d260e88c8a968f02b42058f44967f10247534ae3803e013c76b818c8ae7271c2b947fb90321fcc14c87fa94ff139c2708da094c3142c0d74a33882a102c7284065807205e40328edc946328c4639840918ed28c620a840b19b124b62058d988b8b24b465485c518f524b64968ef91a9d24b60ea81bb1b5d182e65481d318f5172e20a8d1e8b8b07540de8c8a827716742e2406783da019c09d85010cca0c5c5718f410b53173c29d457b8af60ddc1b58ca08af72cfc651413b80ce14040f68ae30a71019e09d85690b260a1c04c86650cba0c5c0408f410c9a019c2eb85cf14c104ee09d857b03da3c3c3058ae30fae0f842ba85a8827715ec5a48099168e3c3c332865d062e2b8c04086490b96175c2e7813b07c115ee7f88b5100fa0204563857b138e29fa2bdca3116a215ec506807d15c60c5c5198ff10ce21994337865d0b52) (q (ReplayFast.packedGroup 6 0x1bc171819317dd04461098b8d161503563c988d2818b0f7c2c9406d8a1a17cc5ba4017802e2edc4f040698bc60a1200bc0c5002e0edc04e83c9011a180c2248bb70b2e012c1a9806d205227444c389c1155a15cc4fa80d506fa01a45b28739129e04443b38731095630f41d08afe81ab1a1428d86b080db40a400b809d0792180c2248597007a012c1a9834313a227043f68aad0ae627d4358837d16ca1ce481880d502921d9c23184aa80d3178455686b106fa054c3594017818a0234301844900b22edc2cb803d0686028403683670992133c28480690e7a005c073815513a20c8c1ae8ef282ab133c264808d01420e4c0f6832303c2099c4a489c1155a086c5d7406d818a180c2248bb70b2e1b7c17b803d068601b40aa89d107b2261a0aacb73011a0c8c398810701da0284557807b00b2191c1ae8fe3003a045c081843d0e960cec33a865d0d1e0bac39e8b8d08de0dc41b2815488df237c4dd901313710dc61ee872d12a101b6814806c86cb26ac28d88df137611e45ed4155937a270c47081730f3501b6062808d0142180c2248bb70b2e1b7c17b803d068627444c3894913822ab42818c4d00da3b9c36489b3018e3642062c60308922edc2cb86df00960d4c062809b02aa40a43614155a05211bc4e885210db237040df81031c91031630184490b2e012c1a980c506ca40a44e886d908de27d4321852102aa0df439a873f06e227642f78a4286e308cc1b889d288df296c11989da86cb40a42b940c5807a0d9426584bf03fa03b45478603089201645db859700960d4c1a186c306461cc41ae8fe301fe040c219843d0e9619d434785db092a031425a89bd136e26fc23789a8896b1b8c2c440c5896a03142c28b808b1312ac3b0873f0b1228cc5c08d490bf625542f789a08d8727444c38949138225f455683d30d8617ba301c03d0c060f7c1b284c903fa03b4547809d0136203402c8bb706861644330868d161e1cc2301cbb70b2511263018bb7089220342c84589933617bc4a644498656165c025835313a215cc1eb81750d12308c4f689c109661d943a98449064e162421e85e31f52253a224c3530096165c19589d107ae27b44e081750d121ac428d84b30ec21cfc4a985ef133e02343b287630c3e1d5c3a9805905ee00f41a1872f08921cc40b7894f01c61dca224c32b0fda041c08e8fe3023624144dc844911951cbe19587ed00b21cbc00e8eb303da232c0b789051372041c08b844992ea0c6430d839f089127065c789c093db1a240ba8237046227b4321c5210d61180e1958bb70b2e1b7c02583530cea19743308bfd13a215cc301809d00fa0f5c3218c2318561f043f64c2b812e027439e834303da3bcc264843d16e9308e195857313a20f5c0ba8c2a8c8715cc4e886df07ae01f40408097013a2edc01e8343151e07f47d781ed0e6202f407b8103087a124c4948e471d2236fc71381d904f21622301c32b17fa165c34b805905ee00f4301809b07c20edc611864306cd30ae61584b28c8719847ba8edf1616190c10a4c238c062ff41f083b7007a0d0c6114c2b8eca1cdc1be834913ca26aa494c46708fa11d44944c238cc2026c39880ed00b218e4585835d1fc610f4249460386562ff42b981750b2e274433a803d00960d4c050808d03fa0d9436c84c9020610f425987650e6e0df40398603069207644d54bfd976e2e0c5fe8a8f181f02341ef80a097fb2edc5c1868d0cc2016401e83430b26026c1ef81fd06ca03b439884c9161f0d747f1838d161d07b602c81ec976f165c1a1853d0a0a183c2f6880d16ea14ec0468c1907be131c2ca866113c62edc77949e3811a02822cbc9e30b2d2ea600283ad073e3102550c47f02e63c1a2cbc9e10b2e40844e8834908822d6216fc54f05be082a4f0c6df102b040c37bcaa10dee308a2cbc59707be20522cbc9e10d2220344f1859693c340844f089e38a0a10fc5ba49e1902a023401e834313a210fc22080fb06ce02842b984c9099e142400b8faf0e7a0e4c1eb835b03c231341338ba90692070c6074815887e07f2406c56d13c11b662b989d107a21b641ee89e3046212d23f6c8150fda08d43fc44b9810a159c25c40178056005400b80688e672004816880c851302f400e406f85121cca034c03d06860074037806893673a7c1d28e8e80db02ec03680a0929f26cc4a78235130101b60c0803d068600ac036471f8e3e0542525cbfd1a1e2ff41d28d0893cb27944ea8233149530a64a18496984b0c2c19d4073811a01ca034c0690e79308e5508d51038635d2550c1cf1541307e12f8da2983b072c2dbc4ef0b6d306e045822e983302342b683df0e7930563468f6e955b146c5564c1381d61bd2608ccd7000503de2f980f6981f086c4a64c0d8996130c29b413f889e04fc2494c09834608ba603c6070b9527e62f589f8960f0f6c13f49ef890e1d1435c8b0704211d6e1768f868e8b04241788136856f1a4c15b472783aa1c9a386c4cb098614ea2d6cfc902121c3c38683c90d7e028403d85ac8e3b16cc12a43b38702186c086857713de1d6c0aa874507650fce2ce80ad20a5046608c83f308b507ee33f871b0e3a1e843c581fb0c01301611b85e89607119c1c089ef89623fb4224477d8c4e27ba188c3110ef919e633c8b02980706e40dd8c9c96932d246d34b51881634a2519ca3316a1) (ReplayFast.packedGroup 6 0x11fc33d8173095e1d943d08345068e16e42108efd0c2a186430b84590b1222b445d880f0a4240e2169c29d0f25038e17d87e3087a22bc46180df05a6038c18dc2f30e950b4e44584a111820bfc33b831b098a1334409853b0a420b4c45f877308d6012c2c2889907a63dcc38a87350e721e94318458586860d1423b8a151066027411987ce88d71dcc29082ff0686106c1e4877b10920a6c2ac85f885a7222c1a182d308360f241a28c190ef6226442484d90cda3d6441942d39116204c2908343068a040c60c889906aa38fc14e84290745038e44582fb0fc6230406f80e308d63f6c16983a288d7230417d888b01c60ae43f180df0026133425b82d3079e016c4408a1085a705c457282d281c710f445780df0a3622fc1c4889906aa038c1ecc1b506860d1c17e8d791cae031c69640e3918619dc3f1886105e20e242cb8899057206d4084861906860d1c1aa80e30bf6348471d80c71ad90e261a1851885f7230c460867701be0d1c24588b7093e185c1ec842705f610f42dc8861115e222c0868389117e161429088131fb60e8c17780e3113211ac0af8bd881c70e2445f8fdb07460ae443082ff01c617fc14c82d39092016c3bd40e385fe0c6c3d3879d0eaa1c243b8877901ca0b4c2b380e3109208fc41981a3051516164618677116e127c30b8389117e0bec43082ff0bfa1e7c3ca87a70e76230c45b86170dee15dc31e889905d611ac0af814c87130bfc18d87730a360e221ecc8c3091622dc30b849f05fe19dc18d8585117e1dcc2ac877111161e1428d83d90b0d161636c82ff118619dc1a2843d084222bc445858510e6204c29086010f4e1ea43aa87210f56054c3bc8c19113121ce15c8ae68f57048c3d5819585de02040ca4585852a2b9a245c48b02290bfe1a183470bc2178c2c242fb85fe3fe2152c2fb054a0924137487186860d1c4208063112921be2f185c090db0d0c1a3881f00c620b225ac343068e17842f184b485d30ba44324853915a018c423482595e61d8a406c31307451f561a1834507920f5450a887e8f7320cc11a88be8f5b0d0c1a283e10f1b02341e3431b86360c841e788328ee7157c2b0889908ee20ca0cac7e3032a21823a5d02907450ade1e783a3056e20da39ec3810f191cc60b186728dff13ac2cf8bbb0dfe1e64562428d8bd60a32397c297103d1cb617586e28def230c23888b68de340841d146e3865a0cec1d146d98f5a0e8a364c343068a11dc28c808d104e22341e38233046a1ffc1d182c100811b0e33d879a8d270bac19683a30d260cf2359c80b06aa200a358c5610abe227423b88368d1f156440e46518a261642301c2af034607a22e0c84f00c622d20dec6f70379150e18f8321103d0e8e43a85c10faa05cc2a183c9074621f41e7882506860d1423e84ad0ec21cfc32888730b56180c4374651874621f41e7801909a60d141a38bc90c8f082c18b82108b830d0c2e0886f068a0e8c43e8603811a019c1e345c1874621f432388530b82180a323c3cf104a0d141d1887d091a21cc2a183c910ea18fe23387408c070c1c089814c8b8321b41d185c110f9150e4368875074621f41a18345142a21bc2a187d5091a21cc81685c1891e180a2a1c87510da0d0c1a28a1510de0f441e78825074621f40b9847d095a1d8439f85ab0c8d12c65ea83c6892b0d141a38bcc877f0d0c1a283be87470e8c3ea8abb074602043ea43a386860e8c2a1851910f10e8e43a81730cf6121c1e78825068a0d1c43787b909621d843b1873f0c3e1e542d58fdd10e62f244298745074612522a1c87502e619ec24381230c5e0f3c4128343068a0d1c2b0855907b6150c2e087630f2a21b424a88531792125c1b68e74879f11dc31f8651205221bc3ea887d0d1e21e435886b310a618642ac83cf154221d2359c6b10ca218fc814887d0d1e21e423b886f0faa0d141a38bc91f2221ca358c63f0ca240a443e87d505e22bb4429468f8c7e194481487d510ea3c8c0fa887d0d1e1c3c7a588528d1f40a423b87b88b5b0bc42d64651a0522c54429863f0faa21d40b9847710de11f41e6886d095a1d843ab85770c8f21cc0ce84890c0518fe814863f01020dc42478871069221b231fd02910fa40a404582e910a634341e4847710de21d4436847b128e1d843ab857710e604542458603869221c22dfc30b056a0cea2cbc49d094622622c4c345068e215c5e488868b0b212403188ae8adb1a04255430d861a3f62286c50d11821a14462450d8cfe1a0445f45039d260e7473e44b58f9a018c3ef419d868a0d1c0ce40e181c2109a24ac2f10c7d11de2bc8343068a02541e3446f86860d1c237836d1ce6102c69a446f9d32102c6a3446b86860d142b683c68297135c26285db06860d1c031801b01ae052c0898b12877f15b41df44498692053a1d0c66315dd045608a8ffc8727120423688bc829f053c3ee437d84aa09b20a7c081029d0dc61a28b0a86cb0254328432384922fba17bc84300c62282156c4bf099614a45f542898ec21c2416842858b7e1bc2133cbdd1d71064e0ec832d1afd05560aa8d9703b235c20aac1cf0396393a036c695055a0d0201ec2ef08ed005e00b803d068605547fd80951e3205fc0fb8dfd00da064a0aac017007a1444045815483270ca402c8731020601d41448fa482ab3fec235822e8293099410b406f82de))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac1e7412981c603840ab843d108a221409481a1868a0f441ee8895183222c2094c3430252106c0d08477105a01a4405829f05660e8a14fc477105a01a440582990e4a010416541298a2604a41d182990635068621e80e1112a038c0ab868107c20684456846709561d8439f87570b5615dc4168f4b10b909fe1a18345068e198c33284b082af038421e88ae81c30d0c1a280e10792055a0acc3d107ba226a070c0e11116038407181a1116e18bc2018343068a0d1c2eb80df00ce0b2c44c8355070239a47358d3307ce0fa4013834b053d039678783a281c3038c34081a1068e175c0708f0f01be019c1d1842702ea2bdc23187650ec21d4c39f82cb01ca09fc3ed87d907021de41aa81590761039616586810bc2221c44b82b706aa0394417884701161dec604804b0c86203a13fc10b0d022bdc3b087570e7e1d943a9817500ce09fc58185770b56194c21888271f42215a13fc067059621fc03382cb0d022bdc18b86bb10b2188c7d08b6f1052226c11a851b0ac209fa165c343068a1e32117c68107d507ae1e787ca834312240ce40e1891e0d1c2eb80e0833f0d0c1a385e110dd05ee23583dd118d055e50a8ab482a70d0c1a283c907a2285444e4129898a133429d8fdb0a6d038e071815302520c2429f81750cf60ae40da843d01be0d1c165817b02ae0bac13a842108f6067c3968d651c1e031c68e419f868e393469280c71ae505ee23b88b3113a0f4425987650ec21cdc3a987091f5a0684426415782ea055c14c8ae506ea1a6a0abc67b057211ec25787610eca1c240ab884508d2068c7f982d110b9055e3a9873708ee086433d84af0ec21d8c384873f0f2a068442083d106aa1de4218842b07b205640ab86530ac620f41d884e505aa067c0bd41a188ee0ae41a2834708d206840d181eb0c063fcc33186691ea208bc289804b03ea08fc0af84a108c20b5a165c1750cf60ae44478885067612bc3b287610f421c2425b82cb0d3a0a6441f846903463fcc42b82d19ea207d411f82d085970bac39682750b720b2a29fc2b901be122a25bc33b08963cf414c82ef107e11a442b448b8026133402d8881144d11a617e824904d50cf602d89c48677118c234847f110e04543ec430982a60ae417dc3a306760c241d142a580b62d0a094c1530572038c094817502e60e8c61287ea8253054c15c82a50fd604a461283a282530a940a9889111920ae407180df08060cf446384b70a360bec094433d919210f445a85e101c6054c44880df067a11ac17d86aa88d70f241e883bf113d0cf60a98891087a22d446482b901c60d0c289846b0b720cf43b583c90a9511ae15287eb10e6054a152c153112210f445a88c90572038c06f8343067a0a94289851b0ed6231c1e48fdb0a960e8c2dc8ba30d350cf60a980df05f7232415c8013099a016c3bd884f05320f3c1d181b31fb612dc0f842e981d609be02d810482a7054c4488153119210f445a80e30d02207406f852104de1fac0b982a5052a0a7414d83cf109e20ec0758881063e227c15bc56715210a960b985e106860d143528357113e0f2450a426f81be10f445a85e1103a148418a8f49010210847c183d704de0a74355415381c610f406f84c5099a19ec152848b056e2064407861708d214ec3ff880b0bc20d0c1a282fb02a61d8425583c907a2285440141538ffe202c2f0849d0e9e0ba43f980eb05520c7c40183d10ef2054c0ab8b02863f0d0c1a28477183228545fc87ac85d31d3c1a18345063e0ba217dc49d06860d1420d877b07921fcc255831f0eca1d843a982e98ee203942ae878d10050ade245843d01be0bec45988bb08d2223c33d82b707463d843b287610ece1db439b873f0f161c8418588c505d21a7422582ef046221947a5883685d30d0c14a8297109a22040258519113a0f441aa84a10bde076441b853f01160bbc174430b8a3e0f7411b86b10b150ade195830f06161a5415b88c50f1e0f745b042fb891619ec24e843d098a133417d85210a760cf414a829d05360f3c1d18f65061e196c34a87bf0a86212c40f8845108e11ac2b085e10c2e195a19ec123087a037c20183430b7e0e8c09482a90636040c1e4841a863705d435583570bc62112094c17506860d1c1b58e4f1a4e0f2405680030d560d5c35785df02510bee18d82fb02ea16fc1d1431b852a0a7414d83cf07463d94187865b0f7e20fa17dc43d110a122c33d80df0bc2221c23484af0eca1db43d087210c02147444683151fb20e8c19a82ef01023e0c42b42a581c60bec3ec87c70fce12d421e87df0cf6037c290833d07460c6c3c487a1207218042dc829b0f9a0a94137433d8a4205d414e8c0506ae1f941e483d1077e1f6a18dc7c7079e0e8c3e582b508d610a43f242fb86360bea15bc88f056e231428f846a85f7038c23f843d05f6223c4598819067a227423b88370e9608c479e433d88fe19ec0b984af0ec21cfc3b2873707a20d542f78837079e1e4c79e81d903ae128217dc43d01c6037c17d847f0cf605cc25787630f2a1d8439f87650ea61cdc19e880b0ffe1d2c19587931e7a1fec14a80eb020a012c2c2880307a210c425086530bf618f22c2c34308ee14643eb44a187a23dca19ec0df068e109c169849701be0d1c1a28bc904df135c00d83cf07463d9415a8309067a09bc32d87bf04a911ae1ee8ef485f7) (q (ReplayFast.packedGroup 6 0xf41a2886110d211ec2de85591d1a3a9403284910c2a04a206ec069114a01a401e885b021222ac08588a701c219fc06e87dd068e0d145e488a3068608bc1ed87610e7e053c41585ab0566224a0a7c069007a216c0848b15115503760a780dd1055053e1838123029e229423183db09561d8439f8347068a2f2445185ab053e224a085c069007a216c08488ab0c460d1c1a28bc90d1a042c1828f410c9a16e4249846301c21a0c034803d10b6188c17b89f7114a210c7b0829903dd049e0338594821701a4084830d11550426034803d10b6038433b862f02120d1c1a28bc9114611c430b849f05ee2294248810b045e1d843b187570f2a1cf4802889305d60bcc23b83a310560c843b885611fb2229a085c069007a042c42d4109868e0d145e488a308e218bc2ac88a7114a1244585810902171f74181814e821301ec0858bdb05d60bcc7ec83a2807b07ac0348109007a1f741a18347062a053c0a98490821b18ec3db830f1dda3d841d1406588f60e5c1ce8825128d00f608684d7098a01a40f585db058a038400d80130032134c2668343068a0d1c2de848102f6095401e83cf041606cc03280e1021a12040bd803d074601a40f584910936049c094403d807a0bfc33b803d13061ed442440659d163a7473b8e291bae37142d380af069a0d3c27f854700c905ee1a1834700c601a422141278cb20c3a01ec61902ea00f2086c1eb06860d1c0868063116a038403488ab024e22f43a888c28297118c08a8392821b07ac461810d05d607ac08487eb01c201a44558127117a1d4445a84910295049e0f581090fd601a41a18345068e0e84093410d83d6213c08487eb05a203840cf831d021a04544618463093a1a040bd889f079a12ac3b0876d0ee21c842b38335107505ee0f581090fd60d141a3812700d209fc221410d83d6230c0f588bd021a127c42781090fd60b44070819f00d222ac18e868108ca05ec3b0876d0e121dc416a82210e420cd61e782990a49088600984cd107606cc1108491062a36e20bdc681095605ec44842d1868a0d1c30a861b024e22f2084c37b05e218640f5812300d20cd424c837109ae13142ed80e107620dec17880e10cee042403488a502e61e6c03d82d0876319dc1a283470b7a3a2c74e863d073e102c56c87b686f707ac034833506e20c74070819f117a230c340822f0d321d842ae87570aee0b2c44f4371890e120c455433583d601a41a1834702a50c6e1a2830b87ca39741cd8e6485a301a40f581230447126c1b841eb81c2088c1a3819d08c607ac185831b036a12540af8069098a13341a180a105a22bba18dc07b1e1e0e8c0b882ed053a2a9a185c1eb044606742318495020e0b14070801909a60c2c03d8f0f07461a0c0b882ed06322f6c30f88130e320c6c19a809d0532212430186468617088c24a815f00d213142668343068e028404f8aef00b60b4632d86690a7616443d641eb84460674231849502be0d1c28b80e10fc61a0418584ab03d61d943d082d10d1a03843f1868100d20d0c1a38f0f07462bbc221866900c6164454487cc85a31f1c18d82d107c10c6e02d8ff086170d0c1a283c9079a0f043ed41eb8d0212d425587650ece1e843c581eb0fca1a343ec85210c020a5414e8341074507ae25a851d0c023bd414e81ea86130d141a38e83081634ea17bc0e100d20d0c1a382f68447088c184830a861b0c341d1430b916e01a4451868d1e1e0e8c23a8f610eca1e8407088b70d0201a41a1834715de110c33480630b222a2442343098616088c0728467068a3d843b087570aee306430d849f0d1a0c74070806911261d4443885e306110c2e03488a50692222a184c6811ec21d943b087a10ee21e042ae865085ef17842f182f685af157c2b0887108ee21b2111c50d00d20b4416b822306360f3c04583090616228c45b88b90fc211d41e6817502120bb47af8fbf046e01ec7d3880e86371434034831b0abe0c2c45188b7105e1f8478783a3046a3d7a18dc8bf117220d4164c3cd0c7d088e16882d70636088c2af85671069088e251850d063a0384034830b114622dc45c882f08ea0f343a687611dda1b9419d877506260e8c11a8f3d0592088a1a5c23505323ba219dc343068e17842f1885286370b4455c430b8616119c1e683b286170c74070806905fe1d6445243098ca6157c45f88b902ea0f340868b0285af143418e80e100d2224c44c889b112e12743a883db08ca186c43884ab0bc61d9477687750f42158441483cf05321e042bf837a85a301a41a1834705670b2c3348aee853f019c1654153874204a61a2834708c2051422c40e39d36102475240e1911e01a41a488a880d3038c0728129098a01a426688c1111e054c3448af70eca1d4c0ba843d11660d0c14f881900b603845a188370a6e0adc28c889c853f01a407188c10d12223c0a98af7098a13343b3878b036a0c2c29d88c503431a340abc0670b2104a62628069099a038c460888f02a61a2457b87670f161d943a98175087a22cc09488190a760c2c11888c5182a20da094c05b01c220dc02082b705962272070c4770c0622747d6884c80d301a40708157087a038c09482af00b6037c4404129910a1314266880b0a7603940d0829d0e4a301411888b1182a20b2034c0e102ae10f444281a1108a178c094805b10161484034829b105a) (ReplayFast.packedGroup 6 0x2c2fb8347037a064c0aa84bd09b2083407f8a7f1e7233a468a8c1f0046102c1f940af8016043426284cd0a722e94005810d098a133429c8f5909b209dc791843f052a002c34985f7022604d427780ae826b0d146c0820d0509044e195810d0b0a0a540058693007a17dc1a284e7015e044c0eb8285013a083463f411386860d1435986b6815f072c0c380af0541043602d829500160064269810d091607a407c8eab17de0c8c12e8fd4821b002c14a84770116028c32a83e0807b043400582c107460a5402d8113007a1954446403d8016222c0ba8441110610fc3ea8b19029e22141a383e3007a221c7af82ef0fb2145c44841138d92002c086805b05820e8c089888d046a2a6c4134113852a002c086805b0ca90436089829500161ffc41f82970219044e089800b0bd60d0c1a38063052a131426688850ffe222c79c89f902ea08fc7b284770882092443f888310ae04a44468539046e0f540718b1905de2242094c85702ea002c79181f5025222447f385cf16de18841e48337110d04a60ba879705de0a22089c29505f5043680f83a282131a4429a861281cb0d0c1a283c907a60f7450a889881c71a2c49e40e198062d2206ec4ff015a05e2057c7050d9501a6332864a80cb0de46e8404f8cf612ba01ec88507c61622005c00b01c60f241df8ab48017037403480e500ca037401e80e100d2135c2628345068e002c2ed804f0922126c5e4812910c221a430a86590d0216f40868e871a0e102c0a08d3e8017038c005831700d20d0c1a383a11e81013e1a283471d061024745400b80ca037401e8345068e013c7418309069a0d3c1308e230016362a027c065068a0d1c0278e85068a0d1c03283ad1a0203741a480ae809f03741a48065068a102c0278d3d075a3394057c03d00d2020424984450b11013e06e834f069a019401e834504c2013c712800b1b19013e1d680dd06920424032804f06860d1467a8e1f1ad202746578ddb006a0612027c3ad01ba0d3c1a4834d0212019401e8343068a02bc2d3800b048e1adc67386fd013a1aa46418035009d042603280dd007a0d141a38e7b02120d341a7840b1d0234e41308e2100163622084c345068e102473d406581ba01a403280e588c607ac0ce80e480cb00f41a2834700ca2f244308109068e0d145e48517092a188425280e301ba00f43e883171e8216e40b0868d01c200642698211041615bc7b786730a2617747a74109868e0194034834302a50196071838900c9035e31183051e810196071803d01c201a4084868109561d943d080d710b2225c03284930922203431181130b7227dc42085e3053217fa089c623060e3d02032c0e10d020374089889f0b7a185c0324113807a2164071868d0c460c0432640d781c21a0425587650f421c0c071803d07020cec42f817b108e035c08987e1026a188c34683010c9616e42ff8f0f05320e8a09ac0e106761a0425587650f42038c06e88bd00ae1a8c1d182950851044e01e811310bd035e423803d10be038419d868101ba01a41a384930922273c406823f0f020a6414180d7089617fc0e185b9101e0ae4519411382260c0c0a64109916e0e0444c40e381c603741a4888c81cb0dc4240814b0fd5038e06e803d01c604240728135033a217c236819e81cb042407180dd007a038403484d7098a176c0728868826b118c08480e301ba0d1c09a85cb0366035c09b41b38186038433f803d068e145c24a88610fa2041c0af83db0f7a01ec07f809e826b118c01e806906860d1c320864510c20f6c19f83a3154a018c221410981c603740708069068a0d1c5e48109026a06cc110814f09260c4c4e783a304b6098414c8ddf073a2d42110c1b3026a0d1c1a28bc901ba038403485cb09260c4c4e783a304b20a646f484091bc506ce09a8347068a2f240348490826b03740cf8347068a2f240f5410981c604240d9813483df0d1c70d84091c1d04d61a3834517920374070806901ca04d40a7840707c6067c45e88470926188c4fb41b3868e0d145e480dd00d2135c26285db0c46053c1f1884713ee1f842498483033d053e1a283471bfe0e747094109868e0d145e480e301ba01a41a181090c46053c03189f7115a11b4249819f868a067a0a7c10905ae038c06e8345108e11b40a7819f9c320e74700414f81c6038409b8313074621240ba827b107d04de0348492826b0d14703839d1c39042607180dd01c201a426b84c506860d1c2ed85c101cb16f42ac8e1c81c7038c1a385dd00d216a2071c0e10cfe037401e8345068e042407283db01c611d425584451792145c24a87650ec61f4408387a10c3e05cc0cf8295029e0c4409b8135074601ec06182371f721fda0cfc03d01c219fc300851b0b11053e14a832d06220e8a071c109062e042401e80e501c219fc1ed80dd03d612ac3b287a1033e3c3c1d180dd03d60384034814f01c639942dc832d0bfd039643081b301c907ae23a846d116d067e2c185810212038433f803d00d2067c2dc85fd0f4e0c5c77684ab10c2188c0d983a30626124c78941b3962a1ee20cfc10900d20c5c327814f8926042e0408aba8213038433f80dd00d2135c2628345068e176c0848bc90726124408588c307b612ac3b287a101c61604300829505fa1b8c18d40e3868e038a085c5bd14bd042626b84c500d2176c070867f01ba))) (q (ReplayFast.packedGroup 6 0x6c02d8802815f0bac009823506860d144148a1505960234033883b16fe0bcc39587ca8097012c06b401b8032021434d82eb002615f426284cd0686006c29c87490ffd006e00584d700360aec0f981e915da181c0d1837c8097004c11a832b0212012c07280130afa002c3eb8827057607cc2208607015e20aa084c013046a0cac2be801900160d0c07287d7104e0aec21f805b19660d5441640e581160ebc009857d0032002c26284cd06860f84051805b057a14e41b587fe81af004c00c85e90faa0422042c08500261f54445408581ca004e009800b0576021402d81f2810b002c0098535111a181c15d8019068e021451980ff015f00641a180af15d5021600580130a6a110445340379f3e057c1724013806e04a404280d7002613340d884c50a72205401b8129010a035c00984cd0362131429c85c481af002c3488013099a06c41a185191eb2035c1d18231104e207c414883302ea1a241e884b30eca1d4c21f8fad1059035e0fc800a810b04ac09480d7002600dc26681b1022a021400984cd03620d0c28c8f59025a21240978840825b04d40c8812c826b20cc414812f87a20422096c12f025a20ca097c01902123ba438d86db06ea077a096c0190016226459086e70e0640ac21f88ae810b0d0c41f85191eb221fc41380850ace064411286e50e2e1d7c445411587460454005412b8016223437888bf06860d1409b81088253004c01b84cd0362205c3f98f590fde1ffc1a185191006159c005843f10160ed440940d7802600dc26681b100160d0c21f80d7102e1ffc3f9880b102614647ac88030fde044e2b383b48213006403740d7806e044c06b82bd0015035e00984cd03620d0c025801901ae04240e08b3a822b1a440fc41138096004c01b84cd036213141a1888d0a72104c0e08b42821300641a1836f1b61035e005869106820e8c00984cd03623d643ff883f025a209a037c6890c3900f634482b6806f1d2c01e800b0882044c4458883006e002c15880eb0e960c8c57488570fb20bb406b403780161104089888311160d0c1a38063110a27e40848f650ade17ac1588f3901d61d2c0c7823f064e006407f8a331e46022c303803700de04a2089c00b13f204247b2847708820ac479c80eb0e96063c1a1834700c60c9c00c811301160c8c08a8a330c0e00dc12f85cf02de0514224837108dd045600c8343068a224c450811506aa020467b839f1c6d045600c81148227002c4fc81091eca11dc22082b11e7203ac3a58343003203fc089832304c22bac0578115914a224c3ee885b05da148a057c409015d044e00582b101fe03ac574410980163ce415885eb0212098400582b105d100f6446803d00160ac41a1834700c6044c00c800b06860d1c22080ff114e2df45198e3b0c0e0db4727411380160d141a38bc910c622fc08982eb05de0bb44638ba10fc9044e00c8343068a1a6c34e83c902b2118c5e540d780322a7201ec0eb00160ac400c8441117e229c574803d153a1f92057c01906860d1c71d836f196d00f6075800b05620c8c57486dc8033035c0058019117e1dcc3a58687088222941a3843f115e02bc01e84c5099a0394095858b022a22dc1f18113025e384208ac7910e421e1c3ca8019117e1d2c0578345068e2f24430875b0fc60454246846311860bbc33c412b8032035c45f80af007a0d0c289851f1686016c40940d78032002c2208347087e1d2c057803d06860d1434480d702562d0c089857b0a260f2457b87670f160b2c046872b0aba162c4538b7d0fca2f247af88628257006426284cd025604be02d8538825703ec06b874b0d1205d400580af007a0a541a18b3507922bdc3b3878b00b6026c165831f1d5a19a42ae861302562c742c5851f0b9e1a3a095c0190e96205c14b884a81af1d2c3448019001610fc057803d0686056457b87670f16035c45888950abe162c289851f1686016c40540d780161104057803d06860d1c06b8893025615ec59a80ff180d04ae00c83e081af02bc01e801902b20d0c1aa83e11be100660058441068e10fc057803d068600641df857b166a03fc30385cb114a224c450835507a237c200cc00b088200f400c83491149006609a83c9001611043a580af007a0a541a1817516320bac00c8081013a2d0c30380d7100e1f7414b82ed1086216c075832281af002c22080d70936124c3108b6e81af002c22080af007a112423c81ee80330f243a58175015e2c64175800b088200f414a801909a60d0c0958b430d4227cc303821504162ba406b822282571d2c3448af70eca1cdc0ba80af16320bac1a18519001611041a3843f007a012c07f812b0a26181c2e588931ee62282095c00b0d2211040958157025d04ae0058441015e00f41a185010256112209bc3c9142a056209ac00b0a6a02bc01e83430549044e057803d06860d1c652836f1be5043602d8477153502be14a82fb06620cbc195803d001604342c280af087e044c405880310260adc3f74113821a02bc7b2800b13f208c439740af865604342c28ab5052a0434057800b02263e1411486690cba136430987071e71044e14a832b021a02bc2c2800b087e1104045832906620cbc349803d03ea0804089880b1006204c40387f709660cdc3b28761101e1d4c38484a51f5a1fcc79c80eb047e05bc08382ce822704340e581d9052a) (q (ReplayFast.packedGroup 6 0x1c0108101005200845de8f568053089c57e84a706f20dbc221827d0842105c5f28291184e1e8c5924021803e17dc3088052800f0be4001c22715fa12940038aa309de00a40198a9f0042000c2108417159e2b0c05681230da21b3c35a87830276032a091c00702ce2a8a001c22715fa00cc54f802115461294249812300061b440b340038d6a000a010c22715fa10542058acf083a2b0a003c2a5030a001c0104033844e168c57e402184fa00cc152810100420e6410f81d514e2049210fc22715fa13841bc8b4716c610741518b7105422d2a003c007073a2db2003c61102022f941138afd094e001c1b78443164a105c6138bc3039a031a003c4ef000e087a158c22715fa2d1c625841d054631441508be2800f18445f284a7000e00d40808443164a100c7a2421f89de24e40e6861107de089c57e84a70202110c58b8403082e087c7a2418587de2af45ad82b104fa2f946108bc7006a0dbc0c242b189de00cc0ea8379127104ee163813a855b129c25285a4854b05a47678b4f1566089c57e84a7163e108c221822715fa2c7c20f8bff003e17dc152860717ca302c5fb859d06de2cfa152c01f00a709f402981d506f22882150c4eb0705087e05580ad043e0e7462c4291959e0dbc61a426f844e2bf4210826e8043009c0108a9e843f129c2528be1043e30e2104c209123d0a1614e855684df181c7ab42698b3616742cf8f2f17cd02de58f8611073100ce0198035016d089e11383a90736310a113c4a509523bfc1d483ab160908761548290841323f448441e38bca10ba0bac2ef0d39058e08185d4828311ec0cc413d8ba217240ca4139830605fc1578f508257060c0bf812a808b011422341318d0a3e32059c6df07861442042c4cf0a0e1414024801c80d714bc0428259024100b6098805b1fe216342c780c90a5614c40f1802d027a02cc035815f02ba098c3dd8211003a01241b08139086e05ea09cc25905c60482098c02d00d602cc02d8ff10b1a163c06485350a5614c42898429151600740f4818f0a22069c0d28130826f18843244131879204f4059806b02c605840ae8107018601ec06f84430b6206541428137093a1a240ba8fc70eca1d843b1876d0f421b9439f861f0f2a1c8409c82eb041a0c5c13482fd16361494098849b024209640bd85530bba10d41bf822708ea082410e88f111ca0504477421d8e7e3f7410e8927207a23fa113c8e91fba2482104cdd71baa32646ad8dcf08120dbc60e4139879204f4059816302c2041c061807b04220a940fa854f0b72176c0bd864d0bba118c2fe87bd11de089c4924137827a02cc0b18161020e030c03d82a104220a940fa854f0412176c3268463027221ac1378923127623ac09b82270dd61ea2137c17105da04cc51686bd0f4204da09cc29f04de05c409c827f0d721b94113834913bd0a86175831705fa0a7c137848304de0a7c09c82a10d7e29bc5368a230f6e0502152c21104da082438e42a1869209be505826f14f10a7e49d826f11f10a161e4813d016601ac083807b053e0bac18b82fd050a048412c817b0bba0a8452489111482295c4eb8a59143e120c25185670b7a2b443bb42a194aa0d24486429f88860f2409e80b300d6058c0b0821103ea16642a7820902f61c7409085dd086a09b422c85b908c60a9415682270dd20a84776829f146d0ab65228a3f12163d3c52042a593ae239c4ea8f4f13b5089e2b3822685431ba47768ad5053f15b45b584ac851b29044eb89fd0cda2942144c8e711ea242c336890e850b28dc52a89088507280c5728a6c84ff28245728a7484f72a045728a1284df1a0c09b82990bc61ab20f6c5091735002e00581ec84bf002c15642598016189208ec00b0239091e0058bec811f002c04740cd8016033211ac00b0bcd08be0058b94844b002c1a84223801616d2079c00b01e508860058a8c83f3002c1c341ef80160d720f5c00b205d077e005903083b3002c81941d78016405a069c00b01a5070e0058fae8367002c7a941a380163c2a0cfc00b1d6906760058eb2803b002c00e41958016136a0c9c18302fe0aac146418b85523d420bdc1610e6105e626384cf0a7505660b986c2825b04b43f64157836e300a0aac2ab0645054e2778b52829f1a2442a414d94e61d0a0a5ca970789050633e8982821f120c53b40cf821e033a09bc6830f0104d60708d4f1aba071463d412f82fe06f408185c4825b013c118823310ed013e4e3804e82573d443f84129898e05fc26785390c2207a2027c7bb1062013c18b8838809f04ac09487c92052208c17e88210c7201ec18c86c1009d04ae09487c908fa20c2094c3150f75045618b87ba821b037c138404f82e611fc3b6804e81d3002c0748055205e3ebc7f740e98016029405180891f5d039e005826f01ce03a47d78fb88213002c02d835081cb13bc1bb818a81af141c0f28f308193023482d4009806a13fc0e08008815f13bc2708d66810b002c313862b1761012e27f81788037118422d8621093500664d488d712fe1e4c4d7401386de0db4662400b80361d2c009800b046e15f43dc810d1025002e00d888b0096006c44c801900160d0c21f82bd165622ba025c74b0036004c00c82cb010a1dcc03388c30ab20ce406481950fc5006e009801b0e9608dc06b401b80161bc4042801901ae1a6c02580af08ee) (ReplayFast.packedGroup 6 0x23421bfc94115de017c0e1437d86a610cc517823d04761a2425c88d505e6268a1a1c103013e04040648213005e16640ec80cf09362c2a117c315045d077634d834302b207721bdc7b1092d073623d837b08fa23c40e688e286f711ec23e891686ef11ec23a8a4e86eb118c1f8893686e73c843078fa286e3026c010430189de10320f3c68d0602188c7a0864d04b6175c0f3811f092506be609804302d206ba1b6c0e11aba31f40e08d50863b063c0f08ff106390736118806e82af272c5a182a7039e07341ce8cd081c303840ab81cd0396323219ac94101a5068e5dc81b7169901de03b838e8337068c0cd833485f30be464781b719090cce341833286c3017c1ff435d82da01dc0f5411b864a046a1acc18f035a0d460f0805c84ff0fdc36f85f106c100ae015827f00390d3e4cc899308fe234a08dc11b04cd0d366be8cc303aa398a19bc47b066d0d1e7158cb11ad61c9c7194345823a2efa1a1ca3d148e27fc529811313b905d64b789a912fe05d44d7434186760ce219fc96312a226c44ce83cb0cd90cee23e847511ad0ce64db847311b9005600a901c866f121c46e43359ac636ac0dc8de081cb38246538d6501ca36b2198c01f15310cbe186832d02b22d9a196c8e1119a0a64468432b94c60ddc1ba8cba864739c41b68e94863f01d4133431d82d21f0a18dc39d1b790c6606f8224862725ec58d899283270aac0c9813c862325ec0378992827b1a4412f90370b22184c2b4813c861f26fc58d898a84d3000c134802081bb03ac19385f300c6037401180bf061d0936193824d01be110c2f9872300461444187c15d087a10ec22a83fe861b25a44c58299138501466ae8de7193a37746f2901d09d20142184c94512f626640a089928607357c6f68c9f03aa0c0a183c0db02090c165558379179d0c0e6af8ded193e37ac2718051803e014217fca6d14062cbc48d41278d1a049a16ecf3711020b7217dc2dd03d10be60e681c11aa90bde7aa85f085eb022404380da85d31a0433b8a8485cb13ac27784e71b490b7628380ba8593016c7d3808701122a2c7dc80db81b6088201cc325004600e4164427f833a09fa16bc93711d6121c4f542d5808606aa168c2cf0196048202bc5e300ad0b3e04c8020859b000c1b142cb8936125c20b8bc881ab25ec4cc80d5132508d64bd869b132508662b78219009e0ca4348823500450b263138194858f017c79242c1858231d41b78d3685830de41b68c70857f153401142bb8cfe1a0453542b780be109a159c329033a05a2158c16b01450ab633086710b210a9e389837906da3332032c2a700ca3252153c36d06de326a13dc0f90041004e009827a854b37241cb8dca851316645bd40e38512198c07142a3892e126c12c87e8854338b41cd8e308523063c0f08021033e02ea144c5cf0d16192213fc117004109f6278827280a30dcc028427b9cb20de4660426f839e0734662426988720d8a133c0fb0041091605a801c84870c9412780cb0039090613d8a50844f09fc520421f8a2a40ea025c067009507b612c845883cb196c334859483bb0a2448441c984260b7410b41a39ade37840db8db2833706fc0e58d5280d7003c008800d0a5201aa0c2c2e3041502de29d85ed016e0c94105417d85fa3e6a08dc11b022e00720bbcd0b074a0e5c702416f87be3afa0b6c32701d600820b4c08b0041059e1c5862917a60f1a021c043007e00820adc50b04ce1b7a079c2a701e5011627481868007000c022413b800607b2092c0031d75048e001815a81df000c07740dd800616c2065c003155d02ee0018bac816f000c25d40b180060722030c0030b65017e00180ba80bb000c796404b8006068a01cc0031dc500ce00180b08047000c3394021800605ba00ac29503ba12f43054007931a252c4c9896d05922642001c003074a0e9c582839707de310a001c003002a09f41ac84fa8007001c0198b2d044e2bf40018417189609bc62887a316bd000e0198b2d0006040c1378c51082a13ac0138bfb02d219ac7ab85f707e6312c1518be3051e09a40cd80d704f22e2a003c003095219bc0b684a5000e00cc13780cb004200e46218b05167231bc166802309d62ecc75c82f5071a017c0298c590a822e642ce80dc8073001c019826f019600841d684e7000619bc0b684a509522c24569824315ea009c1668adf1d720bd41c7854500a62be402e8adb0b3a012a010c39d000e0e7c5824015802a000c25380ff0886100c1138afd0842105c0108b57161900865ab8020802b000c08185f70006049407f801500722d1c27384eb18dd00e659e8b2d0812048a00ac0030cd6197c09280ff0882184c2fb84a9094e07f40b484a502760a8c1fd83f9051e029c00a859b09a2035c1ca8167167a02dc5928b2d055a2c44594800702fa09e401c8ad30482008c03041678952129c00181fd004e0afc61a8c5118162fcc5ce8c47000e05f413c803916120914030c0610d3d04ee1138afd094a317459884eb0b8e009c20a862f1da23042092c0030c0e09f427080ff07320d641584123800e167456980231d4d032e25480030c1e001c27c8af080a700ec0f28f96806703fc00140298996130c29c4007813a000e0018295044e2bf40b4800708460412003c003052a089c57e8169094a2ba424940038006001c0bb402196e22d545b14007854a)))) (q (q (ReplayFast.packedGroup 6 0x8bc07d826703de125c03b8b0a805f027c17a8104804b00bc012411392d6255c14c8976819f000c34885911ede279c0678b83010201ec34890370c26164c1e4813d0ba613d408c81bd200e1fd459987c4819f18e409e40a98ffa1fc440081131011000e15c8002804f0bfc51b4003800605cc308810101fa0c5c093802702e6184400185ed062e040c080809f0772033c4f98215010e02a20b9c1a1000505c60b88ae5058617844b0402f92060bcc1768978804b238c46788d08007406c15c80250206077408080030f7603f4308807f00fa01ec10880050bda009c27b8ff1014605a4044820b04860b9a001c02502061844064851303ba0204001829505d6083417e8f23005e295c4eb8a5913fa290450f8ad10c6e0c842b386190bc6128c1c2402f8a263c7c0b9802f02e210f4113824117ae073c141835502ea08c44e48ae513d105d66508da903763582017c49b02e6055c017817512c626fc56489bc82e723e446e88eb03220a7a012c2b90049055e241848714f500960128fd90006077404080c51706164c04c82ad0246041c1e4807b052a055c7a58bb503c5055e108859903a6079c0f18157059605ca012c1dd0b2602641e48b83206e0ab40628081000615f4175820d1e46040407e81232036041c03d829503a6079c083807b14fe0a9c4e58b4300ca0b042a28025031a1b343bf855b02a226140c481570876114c77f415182fa05440b884871fd5079e1a985270b8a26fc4ce895111ba261438f85ee83c7236c0098a37123605c40f141d394de277c4c98a37123619f424381d283c729bc51189ef1235077610b82b9020602941e4809f010e0ee482889f3181e040400182d5057a033c31c82fd032e084c26484c10bda153c2a882a30b8a117c4ce895112e626dc19c8740839f0cfc4c941ad854603340bd4189851a28da0bec8eb046223720b9c9bf11ba2614179830a828f01ac167411982fe171440840038572000a000c1e100021a9c2778189081a1b345558aa90dde1dba066c451092d02de1768a24814f047400e8497056d000e001868d016e020403e807f014e1eec0d080cd03ce04647ac82b31eaa2e9c278800f026e048208cc0cd0bda079c58040cd8f7603343048f40816f029c10b40a983ce082a053c3170005001e18b85cf034203347a04003857a000c0bc8007014e01f403f819d01520404013c58f00fa01ec1088005059e02dc7a58f591eaa13c401340b78bda2e2417182e104fa02da072c6e115c602b6667839d19b902a600182bd02f2029c08180c90bda39fc04080071fb2144c14a80a31fe20ac4074808b05aa02a423189370232401a054c0a9087a126c01788511b1e36fc1808cd2815302a45b2833b01aa1a741eb814706ae25544b3866d134102a673f802f09ee0dea053c217000f000c08180c9014e01ec040820d1e463c7c00383c9013202a2055c49b092e10f408e8bd7128102a617582952036098c00281230d36041c0ee843d0936401c017800991122342003c003014e08347918f1f057a05e408180c90bda39fc04080e906e613dc6148943126e00bc2be82fd01ca001c1eb870119a636fc0048e6c814f040c00182bd0bda027c4f9808702f9020e03a820a80bb117c49b8733005f0be46538dad03763592001c2950206000c0bf87bb0b8a0bac2c9881b0792050480d87f8800704040014027810609ca001c0031e9600bc791856f0b2219d4081808b01460f2403e807f033a01740408295057a032421e834d1fb20ca42cc8a0d014e12ac3b287030566041c7ac818f0e22100c01380d5043e004c16080ab0152240c1408964814f118c49b837508b20d6c12a841904e5009e0ab8fd9010201ec20184ab0eca1d8c381861f015a08240b987bd014e070c0188027084209cc11f81ad14361d1451e41ad920e0b4c5938a06814f055c53f80a71e8902b634d8bdb1211000e14a8103019200bc03e807f033a017421e834d1fb2020403d8403000a000c1a181071fe20f240ee837d035606b4018800f039e0cec06a821f1f8e051c16080ad01521d943a981e3085a0d544ae41cf89920e44265821114fe055c105811f059624dc20081cf1a262d1c6ca437d810225042e281c3014e087a1a1c2cf05aa106c2e280d480070d4c2888363000617147f8833b07923f1c34d8765028e1d4c7d58342869b020403d82eb041a164c79182ad07920b3c083901b03b90d0e4b482f31199051e46c82f31369033e18a8146805f040c04f80890192017404380d3087a0d8c82889f307720b54201802f0b8a076405380cf2036087e14a80d51396087c160433b81aa26044be89590226252202ec3430102401c156859301fa0b3c083809900fa01ec1e490370206032415e8295067637f402e8aef1fb2084402f859906fa070c7a58f6f006219d424d802700320c2c1a489a6804f29fc0ab834d04121ef40e78d851aca36746428d9b004e137a0e7cae319b6073c653437d835a13242658729041501766fe807d010201ec2c983c9055a283408180c9052a0bac106869b1e4606b44f384c900ba2f7c1c8867506fa07345ed437d91a2055c484433b94fe0ab42c980fd06860b3c0838081093602641e49037057a110c080810301920a542be85c506760dfc21983811fb2084400c8b650b323c9c18581870dda0df21c0c07b052a0bac34d8889056a) (q (ReplayFast.packedGroup 6 0x9343bd40658426013c04f89f30231013e0c1809b06e207bc03a81df168100e60c180e904960002016c02d19e60e94677402d874e0eb4706400b84260b6410b400783de028a001c05b0192000415781390006001c29a813c800f01f4157805b01d6041409c8007034e070c0698443016a3b1a003c2af00b603ac082813903e21c8c0224003800204e402d809f010e0abc07581508003000400180070a56002c03e807f00b62a2c073802d056600e404c829103d101162218bd7066900e6005807f00fa000c000805b1516001c073802d05660ac417d402f9c7a0dbc65c400b8002000c16440099cee0dbc66f40078002000c0f9805b0003000c0008007062e06843dd80091eb2002c06b802e8013000400180070342049c2f683170f76019c78f800900fa01fc04e819d044a0c1c06f8941088610dc0588b00801f26b44af897e800f000408a80070001002e040868d06523c8c7f38f4b1eb208345d385070dea3d5400784f1026e0b42004cad7000301940008f5900122e9c00785071e4608347a5803900061c3429d825509e209b2000c03900ca01fc03e8009000600042b5858d02f21c343e9819d01d2003c068830704ea09c404b82fd157d00060048f1f0072019403f807d010201ec00184290002013c1868b67065a0cdc5b2800b079202742aa8179044a01143b1819d01860c9430f82cf020e04ca005c04f000610a4032808100720cb403f807d00f600242ca866102f20674074800f060e025c005811b12e20094197404f800600e4032807f00fa0204004804f07be027404c81790bda03840d68225033a39fc13d80ab0dc1013e00184290072019403f807d0012165433081790bda1c2c0ce80e9001e0c1c04b800b1de6306403981a2800300e403280810012000c21480010152013c1ef85ed1cfe2bec01282cb1f1e05f472a839d1c89013e05480010f76019403f807d0102000c21484f70b2a19840278025033a03a408b82e7004202d404b8fb6809f38d41d28e2e8003002478f803900ca01fc03e808100f6000c214857d05d60834054804f07920f7c04e8099061205e40ce8225000200cc0e1804917ae10f41a48018809f0194054820d05d6002478f80390102000c21484f70b2a19840a3804f01d217b473f818912860642027c4d5009e39fc0c441478072019403e8009011a30640bc85ed1de6002c05140a980123c7c032800306da02740cd83a51b6e35dc0db8de680bb02f4010403980ca020400486910a5214bc01c83290ade3d640ba8595174e1bd40a3821880730194004852f0a521a440408003085205bc0c6805d0b1a05cc30280a90f7600e4012843f088206cc0e7849b200e305a054c0090c0a05cc032805d0b1a0634348816f0a5e14a403d80030afa083421f8001039e06cc054804e8367008c04c807f00fa02040dc417380ca0174004858d031a05cc348816f1e3e14bc2948081000606b40d98124837300e412c819d044a00cc16841b38eba03840e88441093618ca0d6c1e1038a06fc555405d831a3fc4032807d0d2205bc2ca8ac709ee0204001800906f606b478f80a3087e3edc04481cf00ba036a0d6c18d00123c7c001819b074a07420d1c177037e0c6c6e1419783c22ee40e08ab082e70634348816f00123c7c032852f0a520204001842906da05cc3dd82110b32065c2c68605007206b401282a0832f1a443dd807d0b2a3fc40d9877d0f6505ce0c6869102de002478f852900ca01fc03e800308520bac0cb83c90132068c0b98810834710fc0ce8b97044106661a78993033225ea0cbc065041a0bac0c6869102de002478f807d0102000c21484f70b2a3fc4563837b08be06240c8c2d712a21a744a4418d8012181c032807d0d2202742ca809700fe000c02a80ff044609c20c4c2a502ee086c6d983a51b6d019600180650c7200ba0bac2051e450196032821680e7219c1eb8a1680cb002406b8f5900e60c5460785ed00ca026c10981970b320c7c03a8b0b0cce0dea032c06516f5050e0f081b9037e2d12062cbd1075a2b82039c69102de002429785290c72035c7ac82130b322c2c5bd858d013618140d6807302862ea203bc1a303c101ce011831f05bd019603980a0801301dc2c98099079203140ba80650f7600245c1807f00fa020403d8325000610a400a818d061a2d9c1968225066e06220c6c2110b321eec11082cb00623e3c53f817d1972394c1bc80e4831319ec0618a9304f505f649b833882eb01943dd8003027905ce34d87f880ef0024001807705fa083c3dd82070d42027c0a8c089060d033e469899905e625ea03bc00900060bf43dd820f040e07ac12780d104d5019617e800982e601dc03f807d010201ec06780030852164c1e48009002a0112028c915053623d2022c025061a0cb45b38337159a2ccc06187f50449002603b859301320f2415680c502e6020403d8003085200540128045041a0d1c5da8008808b000c21480cf00ee02040b980150b2600941e4830901320ab4062807b0afa3c8c0ba8dfd05aa014453f82a71396019408380450a8a1b34377877f047a156c34d815082eb00541e4830900f600240ba8050801309a40f381070d3607340044175854e272c03280450d9a1bbc11d821b082632320b9cb8300ed0466043820a80ef000c31c8077005f1a8401740778b2618e415680c50136) (ReplayFast.packedGroup 6 0x16c00b820d0076027404b805500fe0314175807b000210f422082670a7a041c0de831701aa0cbc01640d596ea04a426484cf068903360008105044a133c5458061019204bc36a822a818b0404081801700f6001414a82eb000210f415e82b9056a031475780a31fe20b54046853d029a17140b840c5862e0bf413282b505720af400b807b000a0834175800101320f2421e829502461a5c29e83e102e23c642e280cd007e02fc213405185160a3c28787c2805b0dac06a40178226057400b80fb064e0fb41b88050802f05b4808811300b6057407d806d00aa06ac00084410a7a10f40b6801702d6026c0468095005a05344e88b8514960c8c5c985810df1005e089805b02ba0004133867101420f840628017078e2e4410941bb837e29aa0d1c993038a29b20aec3b902ba05840af863903de2b5c109849700f22c2a0b6c103022700040dd80a4801f0094000817102260c3400785ad0345055e193816d00ba055a0e6c69b0169068649c81a109d23a920d0c4ed1271055e03a8156827304e45b9406f836a06840378146839326f44c289bb0666146c0fd417182e208d20ddcac1013d05c60b88b650d3626044c480b506ad05c60b88992828f02d40a341a1838a06ec0d041c58a42147453541c18206027a0b8c9bd11ba26144dd851b02e104f6037813c835f06bc73341378042017408c412d87da023409b812d078d00ae04b80cb005506fe48d89df146e158412941bb8a3e29b20dcc5b70d8903361ac80cd05a901ae1bb806a836f19a475c41af9a6235fc3d18e6080a7014c0d7414d94e6053208cc0750231012615580488367060c122402b864a00aa0d7d04f05b906b60bf829082c7058c5a141a396d22d9a0b7c16f125a075451841a1950601bc52d419f85da2c6a0ccc8f7125e0a64486419796ba1da201fcdfd06ca00fa0c9ca650a3a299a0c8d06b030d0636555836f1781062e6fd836f195902561f682cc81231c44048809506c5060652e8e1682fb026480441799e3201e41b2414f890611d448d4071830207e449a825100e105360a683db127d02ae2b980ab029e1d1a087c92902f2043a00fcd5f193e007c6af8ded193e07fc6f540d79aca385c0ea8ca6816f082405b80d7058a0bc4104403f8dbe06ac4f3803f078d020e041867b0d0a2a1a034c65d00d104b61b4812c82e705cc0be41898906120447140b7816e28f20becbab1b3d043e494810e82f311b4241893282eb26a4037897e817f02fc5bb4173881e10146cc416f964610542048d4482d3264c4b689990e1e234a028c2890425003e028832c8017002c0074167819e0662028c051053a0a5c47d413b9492282c14c8a78826b329c1b78df480af25ec4cb895b1332234c02b898e818f34bc6bd80c71cbd04b61dd802081eb04b4779409381ea024c56e40e184da16ec13a4043826a0db407086f28047008c09d85f4801b0034090804282af0b84090415180863e5a0a3ca3b0a3a28e209ed00f137902f609e80bd149e0bc450e4143946a29a41798918827b02f417982ed1455043e087892a82730f5c5bc413787820f142b88368824f2dcc18840b9864e400402ec0b900b902d605a8126826700ec114412d8a920afa094c1fd16ea15d45e240b58a4202d452d4127816a261a058c6d7084a104475140ab816202ac11b88ca82330b8455b8254822b114c21340e3862e038a024c5eb0091043626484c10a7103de4f28b5881cf0f841e380e580f218b45c640b18162244a06ec97f135e0bcc46b40d785e6286a064c9c7025902f6480893105de243205ac51f0a362622058c8cb046223b2055c8cb0466239a01dd041007640fc045822c81531eec12340a788fa055a047c1ad032d01de0a18076810719fc17440738ae2059a036c32902d101960c7835080c304a45fa404f88fa2c1a024c7af03ad011680381571255002e14289fb05362932001c9a9135e056446b40018002002c79c800280730c0c1378c7f03b635fa001c00300ca0002001c0390002002c00180eb009e13c4154826c80730c5c000800b00c20004001800b00da03ac02784f102f200e41068f23064e0b3c04e809907be01f403f808100e603dc022827f08860124053407380da163c2c6803900020c9c07582cf07be002c001851101ba110c15480eb009e13c4086406d800203ac00580030b2607947d282930a0e040c18e406b94b212045244039800200e4032c00b00c340dc4e640398016000c000832700720ee4350804f097e06bc0c5404f85ee14ea01cc003000200e404d85ed02da013c10981c90105013e00180390002026c19380590b1a002c7918f590406023c7aa803309e208e201cc003000228a400581e505260c9c28384fd035d002e00083270306002c2f58039009e020403f807d0132067c01080bd0386064c348858d00d6008a027c039001600042f5832703261a440c1825f0b1a14bc0118061032a153c109400b8072000407583270016060c027800101d60c9c01c82cf017a070c018807d0102048404e807b00e640dc036800303420aa43bd821d002a037c12e8047004a29fc577814503c6004c229900701c9013e0399037007200040758003064e084c032804f09920ee40d7821c80e700e41ef8003000216342c785ed01d60c9c039800b80160b3c16d82e1042101ce075832700ca027416780bd0552))) (q (q (ReplayFast.packedGroup 6 0x26c07d805900aa000400483c9000a0f8401f8027202200b2013c99711a626544c787fd12b6264c4a5814f057604c408d85e3093a15840134037800a4044004803b01f6026c00083e1006e00fe19489c71e323fec0f78079007d00ee00080090a7a001400a83c9000a00240078001202200ec4a28057046a049c03389a71f42274201dc00f000a00041f081132022110c07680090a7a00dc194806d1e323fec2bc820d040a08046fe803f025a004c05f80251fc22bba01bc00f000a000400480358692002a016c53d128a274406040278ec21db44b68721207a0d2c4cc8f0f12f5002e29e80d3001603dc6f240239326234c4a589950626158402780cf0a26038a010c0cf0625001615e8004803f1144249400d80ea05ec2a78184800b040c0078001056a00140518ff1011a009c3dd8211004603a2002c009001a008403f8001004e08443dd80fd020201ec00282cf079214f40818295001e110c1f082a904b600b401a803b007e0a1c03c80e5006e114c2278aef1fc201040b380b7003d01060098349017900ee00083e10f76026403e8ffb0126039c0e181170f6500d60008dfd1ff62744017c34901ed00b600784430012000429e810102060a540168b43006a01bc093402d886637f41af85c5023a05d41a08493145d009e132800c804305240064019816a01bc09e400d801e05b403f807b01fa00340008101000a00841f682cf00321eec10881d900471664221814d0046124c087850280470fd400d4019856a05b4080807b000a05b400680fd059e0fb4007806d0002002429e8101029a00647058d411d2e105407b401985d60a54004800f00020ad400c8573039a274200cc0d300de0c4404a80b50bd20722006c15f02c2006402e81830002002429e81010206003c01189f3038600c415482b504ae2bb42b28255001a16bc06981af017a019c60d8f0115dd008e0af81610032017415482570232084200cc0090202040c007802700460ad400c8f19041a09ca00ccff10792000429e829504e60bac18b8145005a02c4022801901ee035a016c00101a600b41a489d0805b01bc016830f0392050405a402782be040c00086c68047057c0e0400d82a605bc065892c80130024044808702ca016c15c8a8b060d002602d81b5001e000404f80a300fa01fc1e4833d0a26018415c8109004617dc21f90210c0e1814306852d0a6607a4068822101e6063c0fb8031034a07840d6804b028a003408f802707fa3cac05f826d0b360bac004802f200e01ac2ec81ba805f1b840d080ac8013016c0da800f00020024803802f014e03c2017c2e5031600ec0c886e080130b9400483490b861e6436981870dc100360c781e100020f8400680f505fa05f4108807104d9009e0f68259050e0492011c05b05720004007809f00fe028c19e806100fa04240f48221034a069c0c781e10a0e02ec068801d17e2067422183e10046168409f88f30259008e19e800100b60ae4007809f00fe028c030807d021207a4283853709e2137411081a5034e063c0f080bb020e00c4068801d2022303428983c900f606d401780830e5202fc070817d05d60c5c02080270046401c444408395de02e47a38143018900be19e800100b60ae4007809f00fe028c030807d021207a4283853709e208840d281a7031e078405d80d1003a4044606802f0e5202fc070817d062e010409a8b3b13e2401c0358299015100be19e800100b60ae4007809f00fe018403e810903d2141c29b84f109ba08840d281a7031e078405d81070062034400e9011018601ec0da8aef01723d1c022802f0276020c06640d381b22e7a059c05b00b205fc059808b03b22f7481f8acb00a102ce02d904102fe01540f780b3036237f4265850f01a610ea059c05b208205fc0078ec7015e01741ae80b281b329f40c940d3801e07bc1b040c180de3792057c0c11d8d00d60578ca91bee359c0b1803515c5033609d81990df60f743de40cb866228c205cc0b9032d031651a8a0112322cbc53340b9866205ca023c99313320564469401d82fe011c00e40a99432282c24288f8812b26ec4c38f5b11bd020639189f90885008e48d8b1b1211003e007802300aa036402c8081062a02a201cc09102f1008e00780810225003e000802300b6110429e800e802f0a3c0db8050801f005c011809d012e016c02c8055001e03ac19380cb020603fc01c817f003a017414780510cd23ae4032c20d04d500e602d8277017206f409581ea8047037c011402d824e068c03781471e7a11f448e83db1235008e3bd800f802e003c04b8055005a1eec03d802300fa070c069800500ba09aa011c103001d007e2e28cc71bfa007c01c826f0b0235fa007c01700fe01f401687bb06321104201800100460ae429e800f01460ac47578ff1011a0b540a680650b321f044ca81b902ed019601682108047110421e801700fa00b43dd807f033a000415c853d001e0ac404a400f802e00041f0809908820ae429e8101087a01f401687bb00fe067403d8211000a0084062825b205213cc2e685d703f21a5c007803f00f2115c0328f3a801f07d400083e1079214f47fd85c501ce008c00740c58042031401f8ffb026e09ca062c079089e0452011c2e3004502567f88095083500ee59b81350c6a062a016c0df018a4044062801700f601f403f8005019a) (ReplayFast.packedGroup 5 0x3edc0a6801101b5002e00180050012002c04589c71e22028c07480fb01fe0174032808b0146005c099400d841a006c063400b8002002400180050016005400680fb012e007c02881830039007e29e903f0379003600a8001001214f4006401d80ba03a200ac009000204e400290110002003c0048005002a03ec00184430166020402a800b00fe025c01a8026802b003c005807f00fa00040048003000a110c50780ed0146022404681b3029a014480880010a7a00544a28307151e106a00ac53d002a0cac4e8400b8016009407d8001001214f40018005001e110c05989e3029a007a005c0010012000c002800f088603b401280b309fa02041f68029202205340058349003900a6000800f1e1e002c7878b8506922512012c0030149008600f8049207d007e5c38b931c16071c6d5401d93a2008200dc2eb04d500664d4899b12fe25344d2898f16ca00f200ac53d062200647244003800a0024007800107920074810800306520c9403b801380460d2407b89a912fe235c0cf896e8007000400e83e10006026c07d843f0026271c0f780388027000c07d800f0136027402c80550c72046c0f78493013a0442001c01d204210fc1e480050012003c00083e10226023403d807d00fe00b407c80110026000c019827b1e7227e40aa804902420ff412e81f7035201cc7ea401387c217dc1e4832902c2023c0268023002600a43038f2b002a124c00d83b7005e063200ac1e10cce058422e810f18022fa46298c6504f21bfa009c329069203dc1824011899e05fc00889c700c203241b381bd1686008a001c001003a0f840468009000a0f24810811300fa01fc016827b087e000c00980910af200e41b28457024a0052009c003001200140098f1f0085004e001800d800a0052001c001003a0f840468009000a0f24810811300fa01fc016827b01f210fc0018f19012215e401c836503ea08341028201025a115c5028125004a004c0b44003803a044c00083e1011a002400283c9204201f403f800f005a00cc0e1803104f6041c07c80c300f610fc01180370052043430386050c1a3c7c04282c7032a250426e83bd024a003400f8211017228141758002806f00dc071849a8047274401140378792038c01b81890156060201bc0dd000500b60008105044a133c0bf87bb00c2032436a81bd05d62d0c189401d803a026c01680eb064e0014004800f08860204763817f03de02bc0ab815a803b0014016888101d60c9c00080090a7a003c1f084430226020404683ed1d8e01ec03e807f0066041c124825d04c24044168801d002a018c229844d02fa01a40128013008d00b601b800f0076)) (q (ReplayFast.packedGroup 3 0xac2000c003000a00240078001001610fc003808b138e3c4404880a301d23c6c07d80ff01de01741ad805f029a04cc249810f001a382472381cb1b1d001e005843f0006001400480010022015402c80fb002a025c13380d5002604e40a6814b078a001c53084c7152a06f2009c011002a01f407f805900aa002c00180050012004c01080530335004e00880150016408400780fb00aa001400480010046004c1a48805005500560059021001e004407d805900aa10fc00180050012000427e80a107da021c0a68015004205440cd4015829a008c1a480188023002c21f8003000a002400080a50146408403e8089011a) (ReplayFast.packedGroup 0 0x42c001800110f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24452 : (runProg 6 (evenMask 217) (s24452,get4 s24452 0) p24452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h72 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s24452 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4222,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1051 86),(R Z5610 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2135,Z6478,Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R Z7542 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),(R Z4562 u100 100),(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1362,(R Z5858 u112 112),Z1362,Z1362⟩,⟨(R u38 Z2365 38),(R Z6755 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3270 63),Z7802,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5131,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u90 Z1533 90),Z6092,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2621 113),Z7010,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5262,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1873 38),Z6252,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2872,(R (R Z7246 u82 82) u118 118),Z2872,Z2872⟩,Z3816⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4322,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1142,Z5662,Z1142,Z1142⟩,⟨(R u108 Z2174 108),Z6572,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3153 127),Z7605,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4652,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5962 u82 82),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6797 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,Z7841,Z3324,Z3324⟩⟩,⟨⟨Z669,Z5165,Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6126,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2667,Z7109,Z2667,Z2667⟩,Z3619⟩,⟨⟨Z941,Z5290,Z941,Z941⟩,⟨(R u38 Z1933 38),Z6298,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2927 49),(R (R Z7290 u82 82) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4440,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1248,(R Z5728 u112 112),Z1248,Z1248⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6622 u118 118),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3215,Z7659,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z452 65),(R Z4716 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1438,Z6006,Z1438,Z1438⟩,⟨(R u113 Z2526 113),Z6830,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩,⟨⟨Z715,Z5191,Z715,Z715⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6172 u82 82),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2700,Z7155,Z2700,Z2700⟩,Z3682⟩,⟨⟨Z976,Z5310,Z976,Z976⟩,⟨Z2025,(R Z6366 u88 88),Z2025,Z2025⟩,⟨(R Z2987 u26 26),Z7380,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4500 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1324 90),(R (R Z5764 u100 100) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,(R Z6694 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z7720,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z504 90),Z5071,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1490,(R Z6046 u88 88),Z1490,Z1490⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6881 u118 118),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3524⟩,⟨⟨(R u79 Z749 79),Z5241,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z6210 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2815 63),(R (R Z7206 u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩,⟨⟨Z1004,(R Z5470 u100 100),Z1004,Z1004⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6420,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3024 63),(R Z7505 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4230,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1058 86),(R Z5628 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u34 Z2144 34),Z6490,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3112,(R Z7548 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z4574 u100 100) u112 112),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1381,Z5875,Z1381,Z1381⟩,⟨Z2380,(R (R Z6762 u82 82) u118 118),Z2380,Z2380⟩,⟨(R u63 Z3274 63),(R Z7813 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5138 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6100,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2632 113),Z7019,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨(R Z887 u22 22),Z5266,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1897 u33 33),Z6266,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2883,(R Z7265 u82 82),Z2883,Z2883⟩,Z3828⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4340,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1176 u88 88),Z5691,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z6586,Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7629,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4668,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5970,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6803 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357⟩,⟨⟨Z688,Z5173,Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6140,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,(R Z7116 u118 118),Z2678,Z2678⟩,Z3637⟩,⟨⟨Z960,(R Z5294 u112 112),Z960,Z960⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6322,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u113 Z2943 113),(R Z7311 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩⟩,⟨⟨⟨Z139,(R Z4456 u112 112),Z139,Z139⟩,⟨(R u90 Z1262 90),(R Z5734 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2319,Z6630,Z2319,Z2319⟩,⟨(R Z3225 u118 118),Z7670,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4732,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1456,(R Z6022 u118 118),Z1456,Z1456⟩,⟨(R u113 Z2530 113),Z6849,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨(R Z719 u80 80),Z5211,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z6182 u82 82),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 Z2738 113),Z7169,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨Z980,(R Z5439 u112 112),Z980,Z980⟩,⟨Z2030,(R Z6378 u88 88),Z2030,Z2030⟩,⟨(R u90 Z2995 90),Z7426,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4512,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1333 90),(R Z5773 u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2351,(R Z6704 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3257 127),Z7770,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5095,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1497,Z6054,Z1497,Z1497⟩,⟨(R u49 Z2548 49),(R Z6914 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3542⟩,⟨⟨(R u79 Z753 79),Z5246,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z6222 u82 82),Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z7219 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3762⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z5504 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2096,Z6434,Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R Z7511 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4238 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5637,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u34 Z2154 34),Z6502,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u108 Z3117 108),(R Z7554 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4588 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,Z5891,Z1392,Z1392⟩,⟨(R (R Z2395 u102 102) u112 112),Z6776,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3295 127),Z7827,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5144 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1541 86),Z6108,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2636 113),(R Z7047 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3601⟩,⟨⟨Z922,(R Z5272 u100 100),Z922,Z922⟩,⟨(R Z1920 u102 102),Z6278,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7275 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3832⟩⟩,⟨⟨⟨Z88,(R Z4354 u112 112),Z88,Z88⟩,⟨Z1187,Z5707,Z1187,Z1187⟩,⟨(R Z2214 u44 44),(R Z6596 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3182,Z7639,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),Z4684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1430 76),Z5982,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2478,Z6818,Z2478,Z2478⟩,Z3415⟩,⟨⟨Z692,Z5177,Z692,Z692⟩,⟨Z1624,Z6148,Z1624,Z1624⟩,⟨Z2686,Z7125,Z2686,Z2686⟩,Z3644⟩,⟨⟨Z967,(R Z5299 u112 112),Z967,Z967⟩,⟨Z1999,(R Z6342 u118 118),Z1999,Z1999⟩,⟨(R u113 Z2955 113),Z7334,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4470,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1268 90),(R Z5739 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2331,Z6652,Z2331,Z2331⟩,⟨(R Z3229 u118 118),Z7677,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5062,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1469,Z6030,Z1469,Z1469⟩,⟨(R u113 Z2534 113),Z6860,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R u15 Z726 15),(R Z5218 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z6190 u82 82),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2745 113),(R Z7176 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3718⟩,⟨⟨Z984,(R Z5454 u100 100),Z984,Z984⟩,⟨Z2035,(R (R Z6394 u88 88) u118 118),Z2035,Z2035⟩,⟨(R u90 Z3006 90),Z7458,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4528,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5786 u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u38 Z2356 38),Z6739,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3261 127),(R Z7780 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5101,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z6068,Z1510,Z1510⟩,⟨(R u113 Z2569 113),(R Z6956 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3548⟩,⟨⟨(R u15 Z761 15),Z5253,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1824,(R Z6232 u82 82),Z1824,Z1824⟩,⟨(R u127 Z2846 127),(R Z7232 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3767⟩,⟨⟨(R Z1021 u88 88),Z5591,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2115,Z6446,Z2115,Z2115⟩,⟨(R u127 Z3062 127),(R Z7532 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z5649 u112 112),Z1129,Z1129⟩,⟨(R u108 Z2165 108),Z6522,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3128 63),(R (R Z7562 u88 88) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4636 u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1401,Z5954,Z1401,Z1401⟩,⟨(R Z2399 u102 102),Z6789,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3317,Z7837,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),(R Z5150 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨Z2657,(R Z7084 u88 88),Z2657,Z2657⟩,Z3615⟩,⟨⟨Z936,(R Z5276 u100 100),Z936,Z936⟩,⟨(R u38 Z1927 38),(R Z6288 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7282 u82 82),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4366,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1203 u8 8) u22 22),(R Z5714 u100 100),(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨(R u108 Z2224 108),Z6608,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3197,Z7653,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),Z4700,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5996,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u49 Z2515 49),Z6825,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3451⟩,⟨⟨Z696,(R Z5187 u112 112),Z696,Z696⟩,⟨Z1631,(R Z6164 u118 118),Z1631,Z1631⟩,⟨(R Z2696 u100 100),Z7145,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3656⟩,⟨⟨Z972,Z5304,Z972,Z972⟩,⟨Z2006,(R Z6354 u88 88),Z2006,Z2006⟩,⟨Z2965,Z7349,Z2965,Z2965⟩,Z3880⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4484,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u90 Z1317 90),(R Z5749 u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2342,(R Z6668 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z7702,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z498 76),Z5067,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1478,Z6038,Z1478,Z1478⟩,⟨(R u113 Z2539 113),Z6873,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3505⟩,⟨⟨(R u15 Z735 15),Z5236,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u33 33),(R Z6202 u82 82),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u38 Z2767 38),(R (R Z7186 u82 82) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3735⟩,⟨⟨Z988,Z5461,Z988,Z988⟩,⟨(R u38 Z2042 38),Z6406,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u90 Z3011 90),(R Z7486 u118 118),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4544,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z5848 u112 112),Z1343,Z1343⟩,⟨Z2361,(R Z6748 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3266 63),(R Z7794 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5123 u112 112),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6080,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),Z6974,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3557⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5257,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1834 34),Z6244,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u127 Z2852 127),(R Z7239 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3793⟩,⟨⟨(R Z1044 u22 22),(R Z5598 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2130,Z6466,Z2130,Z2130⟩,⟨Z3084,(R (R Z7537 u88 88) u118 118),Z3084,Z3084⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1052 86),(R (R Z5613 u100 100) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2136,Z6482,Z2136,Z2136⟩,⟨(R Z3097 u44 44),(R Z7543 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4564 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1363,(R Z5869 u112 112),Z1363,Z1363⟩,⟨(R u38 Z2366 38),(R Z6756 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3271 63),Z7804,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5134 u112 112),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u86 Z1534 86),(R Z6094 u118 118),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2622 113),Z7012,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5263,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1874 38),Z6258,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2875,(R Z7257 u82 82),Z2875,Z2875⟩,Z3823⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4326,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1153,(R (R Z5668 u100 100) u112 112),Z1153,Z1153⟩,⟨(R u108 Z2175 108),Z6576,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3154 127),Z7608,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4656,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5964 u82 82),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6799 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,Z7850,Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z5168 u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6134,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2669,Z7112,Z2669,Z2669⟩,Z3620⟩,⟨⟨Z948,Z5291,Z948,Z948⟩,⟨(R u38 Z1934 38),Z6302,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2929 49),(R Z7291 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4444,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1256 u26 26),Z5729,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6624 u118 118),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3219,Z7660,Z3219,Z3219⟩⟩,⟨⟨Z459,(R Z4720 u112 112),Z459,Z459⟩,⟨(R u76 Z1439 76),Z6008,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2527 113),Z6835,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩,⟨⟨Z716,Z5192,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6174 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7156 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3683⟩,⟨⟨Z977,Z5312,Z977,Z977⟩,⟨Z2027,(R Z6368 u88 88),Z2027,Z2027⟩,⟨(R Z2989 u26 26),(R Z7381 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4504,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1326 90),(R Z5765 u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2348,(R Z6696 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z7727,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,Z5072,Z512,Z512⟩,⟨Z1493,(R Z6048 u88 88),Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R Z6887 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3525⟩,⟨⟨(R u79 Z750 79),(R Z5243 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z6212 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2823 63),(R (R Z7208 u82 82) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3759⟩,⟨⟨Z1005,Z5485,Z1005,Z1005⟩,⟨Z2084,Z6424,Z2084,Z2084⟩,⟨(R u63 Z3025 63),(R Z7506 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4176 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4232,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1075,(R Z5634 u112 112),Z1075,Z1075⟩,⟨(R u34 Z2145 34),Z6492,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u108 Z3113 108),(R Z7549 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z4576 u100 100) u112 112),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1388,Z5879,Z1388,Z1388⟩,⟨Z2381,(R Z6765 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3291 127),Z7814,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5140,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1538 90),(R Z6102 u82 82),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2633 113),(R Z7020 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3593⟩,⟨⟨(R Z888 u26 26),Z5267,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1911,Z6268,Z1911,Z1911⟩,⟨Z2884,(R Z7268 u82 82),Z2884,Z2884⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4344,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1177 u88 88),Z5692,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2210 u44 44),Z6588,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3165 127),Z7634,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4672,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1424 90),(R Z5974 u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2475 u44 44),(R (R Z6804 u88 88) u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3359⟩,⟨⟨Z689,(R Z5174 u112 112),Z689,Z689⟩,⟨Z1606,Z6142,Z1606,Z1606⟩,⟨Z2680,Z7117,Z2680,Z2680⟩,Z3639⟩,⟨⟨Z964,Z5295,Z964,Z964⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6326,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u113 Z2946 113),(R Z7313 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4460,Z141,Z141⟩,⟨(R u90 Z1264 90),Z5735,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2326,Z6632,Z2326,Z2326⟩,⟨Z3226,(R Z7671 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R Z484 u26 26),Z5058,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1464,(R Z6024 u118 118),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6853,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩,⟨⟨(R Z720 u80 80),(R Z5212 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z6184 u82 82),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨(R u113 Z2739 113),(R Z7170 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩,⟨⟨Z981,Z5443,Z981,Z981⟩,⟨(R u38 Z2031 38),(R Z6380 u88 88),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u90 Z2998 90),Z7427,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4514 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5783 u100 100) u112 112),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2352,Z6706,Z2352,Z2352⟩,⟨(R u127 Z3258 127),Z7775,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5098 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,Z6056,Z1500,Z1500⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z6915 u82 82) u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3543⟩,⟨⟨(R u79 Z754 79),Z5247,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 Z1819 34),(R (R Z6226 u82 82) u118 118),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u127 Z2837 127),(R Z7227 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3763⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5505 u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2105 u33 33),Z6438,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3051 127),(R Z7513 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4240 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5639 u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2155,Z6506,Z2155,Z2155⟩,⟨Z3119,(R (R Z7555 u88 88) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z344 79),Z4624,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,Z5895,Z1393,Z1393⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6777 u118 118),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3297 127),(R Z7828 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5145,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1542,Z6110,Z1542,Z1542⟩,⟨Z2647,(R Z7049 u82 82),Z2647,Z2647⟩,Z3602⟩,⟨⟨Z924,(R (R Z5273 u100 100) u112 112),Z924,Z924⟩,⟨(R Z1922 u102 102),Z6280,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7276 u82 82) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4356 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1189,(R Z5709 u100 100),Z1189,Z1189⟩,⟨(R u108 Z2217 108),Z6598,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3188,Z7640,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z437 65),Z4688,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1431 90),Z5984,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2479 u44 44),Z6820,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3417⟩,⟨⟨Z693,(R Z5183 u112 112),Z693,Z693⟩,⟨Z1628,Z6154,Z1628,Z1628⟩,⟨Z2688,Z7137,Z2688,Z2688⟩,Z3649⟩,⟨⟨Z969,Z5300,Z969,Z969⟩,⟨Z2001,(R Z6344 u118 118),Z2001,Z2001⟩,⟨(R u113 Z2956 113),Z7336,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4472,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u90 Z1271 90),Z5742,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2339,Z6658,Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z7682,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z489 76),(R Z5063 u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1470,Z6032,Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z6865,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3496⟩,⟨⟨(R u15 Z727 15),Z5219,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R Z6192 u82 82),Z1765,Z1765⟩,⟨(R Z2750 u118 118),(R Z7181 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3719⟩,⟨⟨Z985,Z5456,Z985,Z985⟩,⟨Z2036,(R (R Z6396 u88 88) u118 118),Z2036,Z2036⟩,⟨(R u90 Z3007 90),Z7471,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4536,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5832 u112 112),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u38 Z2357 38),Z6742,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3263 127),Z7783,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5115,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z6070,Z1516,Z1516⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z6957 u88 88) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3550⟩,⟨⟨(R u15 Z762 15),(R Z5254 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,Z6234,Z1828,Z1828⟩,⟨(R u127 Z2847 127),(R Z7234 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3771⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z5594 u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2116,Z6448,Z2116,Z2116⟩,⟨(R u127 Z3063 127),(R Z7533 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4250,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1130,(R Z5653 u100 100),Z1130,Z1130⟩,⟨(R u108 Z2166 108),(R Z6526 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3140 63),(R Z7563 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u72 Z386 72),Z4640,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1403,Z5956,Z1403,Z1403⟩,⟨(R (R Z2400 u102 102) u112 112),Z6790,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3318,(R Z7838 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5153 u100 100) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6120,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2664,(R Z7089 u88 88),Z2664,Z2664⟩,Z3616⟩,⟨⟨Z938,Z5285,Z938,Z938⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6290,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2912,(R Z7287 u82 82),Z2912,Z2912⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4368,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1205 u8 8) u22 22),(R Z5715 u100 100),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,⟨Z3198,Z7654,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z447 65),Z4704,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1435 90),Z5998,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2518 49),Z6826,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3452⟩,⟨⟨Z697,(R Z5188 u112 112),Z697,Z697⟩,⟨(R (R Z1653 u80 80) u88 88),Z6166,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2697 u100 100),Z7148,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3658⟩,⟨⟨Z973,(R Z5307 u112 112),Z973,Z973⟩,⟨Z2007,(R Z6356 u88 88),Z2007,Z2007⟩,⟨Z2968,Z7367,Z2968,Z2968⟩,Z3881⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4488,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u90 Z1318 90),Z5750,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2343,Z6670,Z2343,Z2343⟩,⟨(R u127 Z3249 127),Z7708,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z5068,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1479,Z6040,Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z6878,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3510⟩,⟨⟨(R u15 Z741 15),(R Z5237 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u33 33),(R Z6204 u82 82),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2775 u22 22),(R Z7198 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3738⟩,⟨⟨Z989,Z5462,Z989,Z989⟩,⟨(R u38 Z2044 38),Z6414,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3012,(R Z7493 u88 88),Z3012,Z3012⟩,Z4160⟩⟩,⟨⟨⟨Z247,Z4550,Z247,Z247⟩,⟨Z1345,(R Z5849 u112 112),Z1345,Z1345⟩,⟨(R u38 Z2362 38),(R (R Z6750 u82 82) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3267 63),Z7797,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5125,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u90 Z1527 90),Z6086,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2607 49),Z6975,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5258 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1837,Z6246,Z1837,Z1837⟩,⟨Z2855,(R Z7241 u82 82),Z2855,Z2855⟩,Z3794⟩,⟨⟨(R Z1045 u22 22),Z5601,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2131,Z6468,Z2131,Z2131⟩,⟨Z3086,(R Z7538 u88 88),Z3086,Z3086⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4226,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1053 86),(R Z5615 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u34 Z2141 34),(R Z6486 u118 118),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u108 Z3105 108),(R (R Z7544 u88 88) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4568 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5870 u112 112),Z1366,Z1366⟩,⟨Z2367,(R Z6760 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3272 63),(R Z7806 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5135,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u86 Z1535 86),(R Z6096 u118 118),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2623 113),(R Z7014 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3582⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5264 u112 112),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1881 38),Z6260,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2878,(R Z7261 u82 82),Z2878,Z2878⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4328,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,(R Z5671 u100 100),Z1154,Z1154⟩,⟨(R u108 Z2178 108),Z6578,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3162 127),(R Z7610 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4660 u112 112),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u90 Z1421 90),Z5966,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6800 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R Z7851 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z677,Z5170,Z677,Z677⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6136,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2670,Z7114,Z2670,Z2670⟩,Z3632⟩,⟨⟨Z949,Z5292,Z949,Z949⟩,⟨(R u38 (R u34 Z1936 34) 38),Z6314,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u49 Z2930 49),(R (R Z7292 u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4448,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1259 u26 26),Z5730,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,Z6626,Z2295,Z2295⟩,⟨Z3222,Z7663,Z3222,Z3222⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4724,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1447,Z6014,Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6836,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3464⟩,⟨⟨Z717,Z5209,Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6178 u82 82) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z7160,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3684⟩,⟨⟨Z978,Z5431,Z978,Z978⟩,⟨Z2028,(R Z6370 u88 88),Z2028,Z2028⟩,⟨(R Z2990 u26 26),Z7394,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4508,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1327 90),(R Z5771 u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2349,Z6698,Z2349,Z2349⟩,⟨(R u127 Z3254 127),(R Z7728 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5090,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,Z6050,Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z6893,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3536⟩,⟨⟨(R u79 Z751 79),Z5244,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R Z6218 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2824 63),(R (R Z7211 u82 82) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3760⟩,⟨⟨Z1006,Z5491,Z1006,Z1006⟩,⟨Z2086,Z6426,Z2086,Z2086⟩,⟨(R u63 Z3037 63),(R Z7509 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4234,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1110 86),Z5635,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2146,Z6498,Z2146,Z2146⟩,⟨(R u108 Z3114 108),(R (R Z7550 u88 88) u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4580 u100 100),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1389,Z5883,Z1389,Z1389⟩,⟨Z2384,Z6767,Z2384,Z2384⟩,⟨(R u127 Z3292 127),(R Z7817 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5141,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1539 90),(R Z6104 u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2634 113),(R Z7032 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5269 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1918 u102 102),Z6270,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2891,(R (R Z7270 u82 82) u118 118),Z2891,Z2891⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4348,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1179 u88 88),(R Z5703 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2211 u44 44),Z6590,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3166 127),Z7635,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4676,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1426 76),Z5978,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2476 u44 44),(R Z6805 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3366⟩,⟨⟨Z690,Z5175,Z690,Z690⟩,⟨Z1617,Z6144,Z1617,Z1617⟩,⟨Z2682,Z7119,Z2682,Z2682⟩,Z3641⟩,⟨⟨Z965,Z5296,Z965,Z965⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6334,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u113 Z2947 113),(R Z7316 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4464,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u90 Z1265 90),Z5736,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2328,Z6642,Z2328,Z2328⟩,⟨(R Z3227 u118 118),Z7674,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5060,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1465,Z6026,Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R Z6854 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3491⟩,⟨⟨(R Z721 u80 80),Z5215,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z6186 u82 82),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u113 Z2743 113),Z7171,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨Z982,Z5447,Z982,Z982⟩,⟨(R u38 Z2032 38),(R Z6386 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u90 Z3001 90),Z7454,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4516 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z5784 u100 100) u112 112),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u38 Z2353 38),(R Z6710 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3259 127),Z7778,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5099,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1503,Z6058,Z1503,Z1503⟩,⟨(R u49 Z2550 49),(R Z6948 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3546⟩,⟨⟨(R u79 Z755 79),(R Z5248 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u34 Z1821 34),(R (R Z6228 u82 82) u118 118),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2840 127),(R Z7229 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3764⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5506,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2107 u33 33),(R Z6442 u118 118),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3056 127),(R Z7519 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4242,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5647 u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u34 Z2156 34),Z6510,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3124,(R Z7556 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z4628,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,Z5927,Z1394,Z1394⟩,⟨(R Z2397 u112 112),Z6784,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3299 127),(R Z7830 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5146,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6114 u88 88),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2655,(R Z7050 u82 82),Z2655,Z2655⟩,Z3613⟩,⟨⟨Z934,(R Z5274 u100 100),Z934,Z934⟩,⟨Z1923,Z6282,Z1923,Z1923⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7279 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4360,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1191,(R Z5710 u100 100),Z1191,Z1191⟩,⟨(R u108 Z2218 108),Z6600,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3194,(R Z7641 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5986,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u49 Z2509 49),Z6822,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3418⟩,⟨⟨Z694,Z5184,Z694,Z694⟩,⟨Z1629,Z6158,Z1629,Z1629⟩,⟨Z2691,Z7141,Z2691,Z2691⟩,Z3652⟩,⟨⟨Z970,Z5302,Z970,Z970⟩,⟨Z2002,Z6346,Z2002,Z2002⟩,⟨(R u113 Z2958 113),Z7340,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4474 u100 100),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1287,(R Z5747 u112 112),Z1287,Z1287⟩,⟨Z2340,Z6662,Z2340,Z2340⟩,⟨(R u63 Z3241 63),(R Z7683 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z496 76),Z5065,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1471,(R Z6034 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2536 113),Z6866,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3498⟩,⟨⟨(R u15 Z728 15),Z5220,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,(R Z6198 u82 82),Z1770,Z1770⟩,⟨(R u38 Z2756 38),(R Z7184 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3722⟩,⟨⟨Z986,Z5457,Z986,Z986⟩,⟨Z2038,(R Z6398 u88 88),Z2038,Z2038⟩,⟨(R u90 Z3009 90),Z7475,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4540 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5833 u112 112),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u38 Z2359 38),Z6745,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3264,(R Z7792 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),Z5116,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6072,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2594,Z6963,Z2594,Z2594⟩,Z3553⟩,⟨⟨(R u15 Z768 15),Z5255,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u34 Z1830 34),(R Z6238 u88 88),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u127 Z2849 127),(R Z7235 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩,⟨⟨Z1023,Z5596,Z1023,Z1023⟩,⟨Z2122,Z6458,Z2122,Z2122⟩,⟨Z3068,(R Z7535 u88 88),Z3068,Z3068⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4252,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,Z5656,Z1133,Z1133⟩,⟨Z2168,Z6530,Z2168,Z2168⟩,⟨(R u127 Z3151 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u72 Z392 72),Z4644,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1412,Z5958,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6794 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,Z7839,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R Z5154 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6122,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,(R Z7091 u88 88),Z2665,Z2665⟩,Z3617⟩,⟨⟨Z939,(R Z5288 u112 112),Z939,Z939⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6292,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u49 Z2920 49),(R (R Z7288 u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4424,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1208 u8 8) u22 22),(R Z5716 u100 100),(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6618,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3200,Z7656,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),Z4708,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6000,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6827 u118 118),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3454⟩,⟨⟨Z702,(R Z5189 u112 112),Z702,Z702⟩,⟨(R Z1655 u80 80),Z6168,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2698 u100 100),(R Z7150 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3661⟩,⟨⟨Z974,(R Z5308 u112 112),Z974,Z974⟩,⟨Z2009,(R Z6358 u88 88),Z2009,Z2009⟩,⟨Z2977,Z7370,Z2977,Z2977⟩,Z3882⟩⟩,⟨⟨⟨Z194,Z4492,Z194,Z194⟩,⟨(R u90 Z1320 90),Z5751,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2344,Z6672,Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R Z7710 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z5069 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1481,Z6042,Z1481,Z1481⟩,⟨Z2541,(R Z6879 u118 118),Z2541,Z2541⟩,Z3517⟩,⟨⟨(R u79 Z747 79),Z5239,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u33 33),(R Z6206 u82 82),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2806,(R (R Z7203 u82 82) u88 88),Z2806,Z2806⟩,Z3739⟩,⟨⟨Z990,Z5463,Z990,Z990⟩,⟨Z2047,Z6416,Z2047,Z2047⟩,⟨Z3018,(R Z7503 u88 88),Z3018,Z3018⟩,Z4164⟩⟩,⟨⟨⟨(R u86 (R u72 Z276 72) 86),Z4552,(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1355,Z5850,Z1355,Z1355⟩,⟨(R u38 Z2363 38),(R Z6752 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3268 63),Z7799,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5128 u100 100),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6088,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2609 49),(R Z6980 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5260,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1843 u44 44),Z6248,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2859,(R Z7244 u82 82),Z2859,Z2859⟩,Z3799⟩,⟨⟨(R Z1046 u22 22),(R Z5604 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,Z6470,Z2133,Z2133⟩,⟨(R Z3092 u44 44),(R Z7539 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4214 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4228,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1057 86),(R Z5616 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2142,(R Z6488 u118 118),Z2142,Z2142⟩,⟨(R u108 Z3111 108),(R Z7545 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4572 u100 100),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1369,Z5872,Z1369,Z1369⟩,⟨(R u38 Z2368 38),(R Z6761 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3273 63),Z7807,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,Z5136,Z618,Z618⟩,⟨Z1536,Z6098,Z1536,Z1536⟩,⟨(R u113 Z2624 113),Z7015,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3585⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5265,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1885,Z6262,Z1885,Z1885⟩,⟨Z2880,(R Z7262 u82 82),Z2880,Z2880⟩,Z3827⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4332 u100 100),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1155,(R Z5689 u112 112),Z1155,Z1155⟩,⟨(R Z2187 u98 98),Z6580,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3163 127),Z7614,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z4664,Z406,Z406⟩,⟨(R u90 Z1422 90),Z5968,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6802 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3353⟩,⟨⟨Z683,Z5171,Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6138,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2671,Z7115,Z2671,Z2671⟩,Z3633⟩,⟨⟨Z951,Z5293,Z951,Z951⟩,⟨(R u38 (R u34 Z1937 34) 38),Z6318,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u49 Z2932 49),(R Z7308 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4452,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1260 u26 26),Z5731,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,Z6628,Z2318,Z2318⟩,⟨(R Z3224 u118 118),Z7669,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4728,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1452,Z6018,Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R Z6837 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465⟩,⟨⟨(R Z718 u80 80),Z5210,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6180 u82 82) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z7167,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3686⟩,⟨⟨Z979,Z5436,Z979,Z979⟩,⟨Z2029,(R Z6372 u88 88),Z2029,Z2029⟩,⟨(R Z2991 u26 26),(R Z7395 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4124⟩⟩,⟨⟨⟨Z218,Z4510,Z218,Z218⟩,⟨(R u90 Z1330 90),(R Z5772 u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u38 Z2350 38),(R Z6702 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3256 127),Z7731,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5091,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1496,Z6052,Z1496,Z1496⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6909 u82 82),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3539⟩,⟨⟨(R u79 Z752 79),Z5245,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R Z6220 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2826 63),(R (R Z7212 u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩,⟨⟨Z1016,(R Z5503 u112 112),Z1016,Z1016⟩,⟨Z2095,Z6428,Z2095,Z2095⟩,⟨(R u127 Z3045 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5636,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u34 Z2153 34),Z6500,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u108 Z3116 108),(R Z7553 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4584 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R Z5887 u82 82),Z1390,Z1390⟩,⟨Z2393,Z6775,Z2393,Z2393⟩,⟨(R u127 Z3294 127),Z7820,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5142,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1540 86),Z6106,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2635 113),(R Z7034 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3596⟩,⟨⟨Z917,(R Z5270 u100 100),Z917,Z917⟩,⟨(R Z1919 u102 102),Z6272,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2902,(R Z7274 u82 82),Z2902,Z2902⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4352,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z1180 u88 88),(R Z5704 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6594 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,Z7636,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R Z4680 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1428 76),Z5980,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2477 u44 44),Z6810,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3412⟩,⟨⟨Z691,Z5176,Z691,Z691⟩,⟨Z1623,Z6146,Z1623,Z1623⟩,⟨Z2684,Z7121,Z2684,Z2684⟩,Z3642⟩,⟨⟨Z966,Z5297,Z966,Z966⟩,⟨Z1977,Z6338,Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z7317 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4468,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u90 Z1267 90),Z5737,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2330,(R Z6646 u118 118),Z2330,Z2330⟩,⟨(R Z3228 u118 118),Z7675,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u76 Z486 76),Z5061,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1468,Z6028,Z1468,Z1468⟩,⟨(R u113 Z2533 113),Z6859,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3493⟩,⟨⟨(R Z723 u80 80),Z5216,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u38 (R u34 Z1730 34) 38),(R Z6188 u82 82),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨(R u113 Z2744 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨Z983,Z5452,Z983,Z983⟩,⟨(R u38 Z2033 38),(R Z6390 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u90 Z3004 90),Z7457,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4524,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1337 90),(R (R Z5785 u100 100) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2354,(R Z6712 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z7779,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5100,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,Z6066,Z1504,Z1504⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6952 u88 88),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3547⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5251,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u34 Z1822 34),(R Z6230 u82 82),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2841 127),(R Z7231 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3765⟩,⟨⟨(R Z1020 u82 82),Z5587,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2108 u33 33),(R Z6444 u118 118),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3057 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4244,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5648 u112 112),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 Z2163 108),Z6518,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3127 63),(R Z7561 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u72 Z380 72),Z4632,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1399,(R Z5947 u118 118),Z1399,Z1399⟩,⟨(R (R Z2398 u102 102) u112 112),Z6786,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3316 u112 112),Z7831,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z656 79),Z5147,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6116 u88 88),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2656,(R Z7052 u82 82),Z2656,Z2656⟩,Z3614⟩,⟨⟨Z935,(R Z5275 u100 100),Z935,Z935⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z6286 u118 118),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R Z2910 u88 88),(R Z7280 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4364,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1200,(R (R Z5713 u100 100) u112 112),Z1200,Z1200⟩,⟨(R u108 Z2223 108),Z6606,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3195,Z7652,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z441 65),(R Z4696 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1433 90),Z5994,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2514 49),Z6823,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨Z1630,(R Z6162 u118 118),Z1630,Z1630⟩,⟨(R Z2694 u100 100),Z7142,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3654⟩,⟨⟨Z971,(R Z5303 u112 112),Z971,Z971⟩,⟨Z2004,(R Z6350 u88 88),Z2004,Z2004⟩,⟨Z2961,(R Z7341 u118 118),Z2961,Z2961⟩,Z3878⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4476 u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u90 Z1315 90),(R Z5748 u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2341,(R Z6666 u118 118),Z2341,Z2341⟩,⟨(R u63 Z3247 63),Z7699,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z5066,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1473,(R Z6036 u82 82),Z1473,Z1473⟩,⟨(R u113 Z2537 113),Z6870,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3501⟩,⟨⟨(R u15 Z731 15),Z5235,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u33 33),(R Z6200 u82 82),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u38 Z2761 38),(R Z7185 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3733⟩,⟨⟨Z987,(R Z5460 u112 112),Z987,Z987⟩,⟨(R u38 Z2041 38),Z6402,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u90 Z3010 90),Z7485,(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4542,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,(R Z5843 u112 112),Z1341,Z1341⟩,⟨Z2360,Z6747,Z2360,Z2360⟩,⟨(R u63 Z3265 63),Z7793,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5120,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6078,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),Z6973,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5256,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1831 34),Z6242,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u127 Z2850 127),(R (R Z7236 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩,⟨⟨Z1037,Z5597,Z1037,Z1037⟩,⟨Z2125,Z6460,Z2125,Z2125⟩,⟨Z3071,(R Z7536 u88 88),Z3071,Z3071⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,(R Z5659 u112 112),Z1141,Z1141⟩,⟨Z2169,Z6570,Z2169,Z2169⟩,⟨(R u127 Z3152 127),Z7597,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4648,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1416 u26 26),Z5960,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6795 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,(R Z7840 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),(R Z5156 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6124,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2666,(R Z7094 u88 88),Z2666,Z2666⟩,Z3618⟩,⟨⟨Z940,Z5289,Z940,Z940⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z6294 u88 88),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u49 Z2921 49),(R Z7289 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4432 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,Z5725,Z1235,Z1235⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6620,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3201,Z7657,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z450 65),(R Z4712 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1437 76),Z6004,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2525 113),Z6828,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨Z704,Z5190,Z704,Z704⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6170 u82 82),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2699 u100 100),Z7151,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3680⟩,⟨⟨Z975,(R Z5309 u112 112),Z975,Z975⟩,⟨Z2024,(R Z6360 u88 88),Z2024,Z2024⟩,⟨Z2986,Z7379,Z2986,Z2986⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4496,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1321 90),Z5752,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2345,Z6690,Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z7712,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z5070,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1482,Z6044,Z1482,Z1482⟩,⟨(R u49 Z2542 49),Z6880,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3521⟩,⟨⟨(R u79 Z748 79),Z5240,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z6208 u82 82),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R (R Z7204 u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨Z995,(R (R Z5469 u100 100) u112 112),Z995,Z995⟩,⟨(R u72 Z2066 72),Z6418,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u63 Z3019 63),(R Z7504 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4168⟩⟩,⟨⟨⟨(R u86 (R u72 Z285 72) 86),(R Z4560 u100 100),(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1356,Z5852,Z1356,Z1356⟩,⟨Z2364,(R Z6753 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3269 63),(R Z7801 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5130,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u90 Z1532 90),Z6090,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2610 49),Z7009,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3561⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5261,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z6250,Z1871,Z1871⟩,⟨Z2866,(R Z7245 u82 82),Z2866,Z2866⟩,Z3813⟩,⟨⟨(R Z1048 u22 22),Z5607,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,Z6472,Z2134,Z2134⟩,⟨(R Z3094 u44 44),(R Z7540 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4216 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24452 ok24452)
