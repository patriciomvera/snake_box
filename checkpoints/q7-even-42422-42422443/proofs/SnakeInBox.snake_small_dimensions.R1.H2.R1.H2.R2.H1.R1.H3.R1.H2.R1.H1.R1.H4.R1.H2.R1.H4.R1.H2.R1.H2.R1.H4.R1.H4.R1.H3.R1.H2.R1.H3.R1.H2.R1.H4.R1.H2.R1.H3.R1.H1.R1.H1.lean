import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s37284 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 1098999264753647628) (lf 57349)) (node (lf 778267) (lf 131954482479180) (lf 9003074065242245660740) (lf 778267)) (node (lf 13893197967) (lf 102258474123304) (lf 13893197967) (lf 13893197967)) (node (lf 1990771) (lf 122606687027238) (lf 1990771) (lf 1990771))) (node (node (lf 22541129293831) (lf 3473791) (lf 120960775782420) (lf 22541129293831)) (node (lf 10920940896786378424328) (lf 1008885487810969616) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16711884953) (lf 119852807847980) (lf 16711884953) (lf 16711884953)) (node (lf 136905641238745) (lf 909835982755938374) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10035172900632860393480) (lf 878301993364799516) (lf 8560054953404329705510) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 981868287690604568) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925315) (lf 981897974504865868) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 7231790284410349322248) (lf 8657969249) (lf 8657969249))) (node (node (lf 7896026202252887867526) (lf 138549404860460) (lf 990900781618610226) (lf 7896026202252887867526)) (node (lf 47834057990151) (lf 783712100156801052) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 882782499154460684) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 7748299120674179547148) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597575) (lf 3408225) (lf 9002749779680795328532) (lf 1597575)) (node (lf 2214797329) (lf 1008923977362178134) (lf 1098997069891141706) (lf 2214797329)) (node (lf 6107619411) (lf 981886979388424232) (lf 6107619411) (lf 6107619411)) (node (lf 16309182643) (lf 122610311839786) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885902347) (lf 107212047745040) (lf 8560036937906308562980) (lf 2885902347)) (node (lf 59926403915789) (lf 79169937899536) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029675210) (lf 1135039055815114796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 120959835824202) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 9002893904764476096550) (lf 5570207763)) (node (lf 135252212498582) (lf 783709903146827800) (lf 135252212498582) (lf 135252212498582)) (node (lf 6778560549) (lf 9298140911126400680014) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 6272640657369000624136) (lf 3178761) (lf 3178761))) (node (node (lf 84122707067016) (lf 1080959579020197934) (lf 909834881834975288) (lf 84122707067016)) (node (lf 15638143175) (lf 1008892084880834588) (lf 15638143175) (lf 15638143175)) (node (lf 68726792429613) (lf 1004392886789505044) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162419) (lf 9002749775282748817420) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 972875385979420692) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 1135030264486920288) (lf 134155184308340) (lf 88255274414891845003001860)) (node (lf 5570600981) (lf 1008923970718318632) (lf 5570600981) (lf 5570600981)) (node (lf 138554908754148) (lf 1098976173398679602) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 24740957921293) (lf 1008913528579162128) (lf 9002812838871671652388) (lf 24740957921293)) (node (lf 96218744414351) (lf 7896134284241535614992) (lf 96218744414351) (lf 96218744414351)) (node (lf 778331) (lf 123151745384500) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 127557845188703) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3556941843) (lf 113262784528424) (lf 909820588183715882) (lf 3556941843)) (node (lf 12550824107) (lf 9297978751853001097240) (lf 12550824107) (lf 12550824107)) (node (lf 7986798663) (lf 1004384089891045384) (lf 7986798663) (lf 7986798663)) (node (lf 3375385) (lf 891787497708126216) (lf 3375385) (lf 3375385))) (node (node (lf 12550627475) (lf 131954482479156) (lf 127557845188664) (lf 12550627475)) (node (lf 58829174317131) (lf 8043708243428550230044) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584210991) (lf 118757188689940) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 8707664920497642422284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 972885281584218132) (lf 2617319431)) (node (lf 1035923583015338118) (lf 9297843639466133225488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116164759) (lf 102258474123308) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 891820484734795844) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 878301993096364056) (lf 990902979702374436) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 6420169582758764707864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 876647) (lf 1117024657037197364) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 1099008059235991647) (lf 1007711) (lf 1007711))) (node (node (lf 85772108734596) (lf 107214866432044) (lf 882803388063350834) (lf 85772108734596)) (node (lf 565315) (lf 8855446045267516456984) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 122610311561224) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473695) (lf 990907375869902856) (lf 3473695) (lf 3473695))) (node (node (lf 10537361557) (lf 1008908582051905594) (lf 8560199085085080240196) (lf 10537361557)) (node (lf 1053962173196812426) (lf 5100634152) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 882795693293994020) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293515) (lf 8707754992490189996044) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 90119) (lf 3359063) (lf 6125057704176870785044) (lf 90119)) (node (lf 778255) (lf 138551552344140) (lf 1098997069622706246) (lf 778255)) (node (lf 131405532717199) (lf 123151745187880) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896947) (lf 1004418176765280294) (lf 7986896947) (lf 7986896947))) (node (node (lf 9740061028098481635332) (lf 89619861889040) (lf 1044956069761974292) (lf 9740061028098481635332)) (node (lf 90068884532266470469812234) (lf 79168327221264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033349713947) (lf 138546787221548) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905708339416) (lf 118760544133190) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1224996691971768328) (lf 89620667269148) (lf 8560090982201348735014) (lf 1224996691971768328)) (node (lf 1499191) (lf 1134990677302902808) (lf 1499191) (lf 1499191)) (node (lf 1597603) (lf 1008923970718318668) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 9002677715489687502856) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 878301994572759086) (lf 9002920932959310135346) (lf 31337759285257)) (node (lf 12027736550504384708614) (lf 85767007600668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 909804096918732812) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 8707529812508821061644) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3514795) (lf 8560036929110215540756) (lf 1335443)) (node (lf 303139) (lf 1008926174237950042) (lf 8707908148962381332554) (lf 303139)) (node (lf 6107586579) (lf 1135009369000722472) (lf 6107586579) (lf 6107586579)) (node (lf 8389599349) (lf 1099000916034355242) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403029131) (lf 107212047810576) (lf 7231889378995314442276) (lf 10403029131)) (node (lf 1351139264859242508) (lf 1080943082922737680) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 9224371956382669815962) (lf 1116988373152989230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1099000918181838922) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 4496654376) (lf 1044953871946678310) (lf 10403094675)) (node (lf 66524279136309) (lf 83567984410648) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638241445) (lf 9298167937122211463254) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 8560036922513145774088) (lf 3326217) (lf 3326217))) (node (node (lf 118757524668552) (lf 1135002774548742190) (lf 1044942872669356088) (lf 118757524668552)) (node (lf 1908933) (lf 819740899189112860) (lf 1908933) (lf 1908933)) (node (lf 110016382146554406048989228) (lf 1004400583371014164) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424565) (lf 8560036924712169029644) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 9002812830075578630164) (lf 11074084997)) (node (lf 125355399856260) (lf 5756068777307456864272) (lf 1062977070173093992) (lf 125355399856260)) (node (lf 186924762021908) (lf 1008926169741606952) (lf 186924762021908) (lf 186924762021908)) (node (lf 8121147495) (lf 108858027065400) (lf 8121147495) (lf 8121147495))) (node (node (lf 80999653353768227677749252) (lf 1134996725959720976) (lf 1044925280483213348) (lf 80999653353768227677749252)) (node (lf 1433745) (lf 8265105194513416765456) (lf 1433745) (lf 1433745)) (node (lf 1827035) (lf 1008919572671742004) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 134154915053663) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29138736029701) (lf 123158389325864) (lf 1062942977796014122) (lf 29138736029701)) (node (lf 16845856939) (lf 927825091357147160) (lf 16845856939) (lf 16845856939)) (node (lf 15638257863) (lf 74773166489608) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 120955406319624) (lf 3490073) (lf 3490073))) (node (node (lf 14698373275) (lf 107214598144054) (lf 129757136912440) (lf 14698373275)) (node (lf 58829174300683) (lf 9298086840443081441308) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449731119) (lf 1044916484390510612) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 909804095509299212) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 9002893894868871446548) (lf 4765048839)) (node (lf 22542605918217) (lf 6862891436130552741904) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798002144061571222) (lf 123151745187884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 945863680263340100) (lf 2039929) (lf 2039929))) (node (node (lf 9731956875) (lf 927848735823216664) (lf 9002956954059747770404) (lf 9731956875)) (node (lf 1089971177395601554) (lf 8264843990133075312664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942115) (lf 1008906378532192310) (lf 942115) (lf 942115)) (node (lf 115457138689183988937637950) (lf 6124949611188743929864) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691192343) (lf 13086851116) (lf 1044932977064607794) (lf 3691192343)) (node (lf 1614019) (lf 9298239960631389061144) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 1098953083654496264) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 1062968268442927112) (lf 3195173) (lf 3195173))) (node (node (lf 14832345243) (lf 1116999922454822970) (lf 990907379896434756) (lf 14832345243)) (node (lf 59928551710733) (lf 123151745122344) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657386792662171752) (lf 1004413778584485924) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457357) (lf 8560199054298754662412) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 7231862348601457147924) (lf 1106053)) (node (lf 1826971) (lf 1008919577168183374) (lf 9003074066341757288518) (lf 1826971)) (node (lf 1695889) (lf 100060658843688) (lf 1695889) (lf 1695889)) (node (lf 16577896691) (lf 1062972118746890278) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268778631) (lf 123156241842243) (lf 9003056024455457079316) (lf 10268778631)) (node (lf 837765199679471754) (lf 927820693310373904) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 138003542139091) (lf 1080977167783411756) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 1044943972181205062) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731940489) (lf 963877533110681628) (lf 120957419585574) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 83567984345112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 1135030259721961548) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 738665109437841416) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598996) (lf 927837191689322542) (lf 1044953872751984690) (lf 10330428900450345598996)) (node (lf 8486466157489704943750) (lf 1008892084880769052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 120955675074572) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457325) (lf 738667308461096972) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3260771) (lf 972870987932844052) (lf 872488965)) (node (lf 1351843) (lf 1117012567442522202) (lf 1098997070428012626) (lf 1351843)) (node (lf 63228026183699) (lf 123151745384488) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389566517) (lf 1004410480989077554) (lf 8389566517) (lf 8389566517))) (node (node (lf 13624270987) (lf 89619861962768) (lf 8560054952304818077732) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 9150404794865009737744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 139103322218653) (lf 1008906378532012084) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 1044950569250971730) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161207443) (lf 10939170856) (lf 1098999266498478118) (lf 14161207443)) (node (lf 31339638497305) (lf 1008889885857579032) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 972870987127537672) (lf 3326221) (lf 3326221))) (node (node (lf 6107144219) (lf 10939367476) (lf 120959567183928) (lf 6107144219)) (node (lf 15637979273) (lf 8855274910680699322396) (lf 15637979273) (lf 15637979273)) (node (lf 131957302051044) (lf 882786897200971796) (lf 131957302051044) (lf 131957302051044)) (node (lf 3424567) (lf 7305676342096147333132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 945837291111645204) (lf 13221601413)) (node (lf 30239724216359) (lf 6715299469142098378768) (lf 30239724216359) (lf 30239724216359)) (node (lf 12618104422856248573974) (lf 1135030259721961512) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986798647) (lf 14764728376) (lf 7986798647) (lf 7986798647))) (node (node (lf 702640716170477700) (lf 89620398538776) (lf 7748515306650433257508) (lf 702640716170477700)) (node (lf 16107552912) (lf 8855446040869469945872) (lf 16107552912) (lf 16107552912)) (node (lf 193522637217886) (lf 1008923970718318644) (lf 193522637217886) (lf 193522637217886)) (node (lf 1139548161054703836) (lf 129757136912479) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 83417800140907063963435012) (lf 138549404860456) (lf 8707755008982864412714) (lf 83417800140907063963435012)) (node (lf 2072763) (lf 1134990677303197720) (lf 2072763) (lf 2072763)) (node (lf 16577781959) (lf 891787499385962504) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 7453367386077380771848) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 1008906383028650038) (lf 1099008059235991608) (lf 18143888187405)) (node (lf 99740291233316286277107722) (lf 9298167905236374257692) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 1098959680724000788) (lf 16175194287) (lf 16175194287)) (node (lf 3211591) (lf 1062926485121597452) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 7748542319452104507412) (lf 13355786375)) (node (lf 57727112241161) (lf 8855139796094808195088) (lf 57727112241161) (lf 57727112241161)) (node (lf 136904298930391) (lf 100060658843692) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950943288) (lf 120959433171012) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222791) (lf 1135014318682636312) (lf 1098997067341004836) (lf 11745222791)) (node (lf 31339638579221) (lf 83565836828696) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990885) (lf 8855401025763917086774) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 7453115184498247565320) (lf 2023647) (lf 2023647))) (node (node (lf 10268893319) (lf 119857706909740) (lf 7453367409167124955186) (lf 10268893319)) (node (lf 1613893) (lf 819740897712603164) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 738667311078342668) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 8707908112678497615880) (lf 3326245) (lf 3326245))) (node (node (lf 14832345229) (lf 113262784528460) (lf 1044953873959944260) (lf 14832345229)) (node (lf 1495254455082844172) (lf 95661001654312) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16175194349) (lf 122610043355172) (lf 16175194349) (lf 16175194349)) (node (lf 3457359) (lf 990907376138338316) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 972867689397911572) (lf 1597573)) (node (lf 122056126677134) (lf 1135020366734786638) (lf 9002956974950468698186) (lf 122056126677134)) (node (lf 1843345) (lf 1080963973643681832) (lf 1843345) (lf 1843345)) (node (lf 16577880275) (lf 1004410480452206634) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 878287698908119056) (lf 747687701855387684) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1116971880478507024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003407855819) (lf 1080987063388209196) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 1099000917913403462) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 7748515307749944885286) (lf 1204243)) (node (lf 135801968320663) (lf 1080947480969183256) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693637) (lf 8043744299713359953998) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 990882087102087176) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 981880387217866798) (lf 1098999267303784498) (lf 84122774184073)) (node (lf 13356277897) (lf 783712102170083356) (lf 13356277897) (lf 13356277897)) (node (lf 68726792478765) (lf 1062926485121916940) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440943) (lf 972867688861040652) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 801722101290909716) (lf 1409392645)) (node (lf 1351717) (lf 1080987068958376032) (lf 9003056058540317540434) (lf 1351717)) (node (lf 1089988771729391762) (lf 1008919572671741992) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 122610311905330) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7453250302387237781643) (lf 963877532305375248) (lf 7453286336677250744356) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 9150422809263519252496) (lf 16040452267) (lf 16040452267)) (node (lf 138553297944732) (lf 1008908577555300404) (lf 138553297944732) (lf 138553297944732)) (node (lf 1711438235534573676) (lf 1098993765584724050) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1220629) (lf 107214866432040) (lf 990889785965297706) (lf 1220629)) (node (lf 1531963) (lf 819738700165857304) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 14967078975) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 7231925392399170682888) (lf 3457297) (lf 3457297))) (node (node (lf 10537361555) (lf 119852807651363) (lf 118761349333048) (lf 10537361555)) (node (lf 15638143113) (lf 1080949679992700956) (lf 15638143113) (lf 15638143113)) (node (lf 1957999) (lf 909808494965243924) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 9002776796880513089548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 1062930883168108564) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 8043465042451602014224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311441748119) (lf 95662612267052) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 129757338239032) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771370446980) (lf 107212584615960) (lf 8707745998485074772004) (lf 85771370446980)) (node (lf 32439150206995) (lf 9298239956233342550032) (lf 32439150206995) (lf 32439150206995)) (node (lf 1585337444088922144) (lf 1117012562409111604) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056863) (lf 134155385667700) (lf 1056863) (lf 1056863))) (node (node (lf 702645114753925252) (lf 10939170860) (lf 1062970469747884074) (lf 702645114753925252)) (node (lf 516155) (lf 9150512885654113337368) (lf 516155) (lf 516155)) (node (lf 62129454243881) (lf 1004418174752014344) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522845) (lf 9002893888271801679880) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635340) (lf 102265520750650) (lf 9002902928456405270596) (lf 1279039888305635340)) (node (lf 129206509461643) (lf 95660598984744) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 1004396186398179364) (lf 16040911023) (lf 16040911023)) (node (lf 3342663) (lf 990899679556829196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 972892978165727252) (lf 13355901063)) (node (lf 57728185999369) (lf 79168327188496) (lf 57728185999369) (lf 57728185999369)) (node (lf 136903762043033) (lf 102259682132012) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872528070710125199416) (lf 1062957271447494724) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1187857) (lf 107212853051420) (lf 8707908128071660404772) (lf 1187857)) (node (lf 64324987412501) (lf 837753097467265048) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990887) (lf 9298276005921082507318) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 8707493781512778776584) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 131952334995500) (lf 8560172053591711318066) (lf 14429642899)) (node (lf 15369543813) (lf 1008892084880736284) (lf 15369543813) (lf 15369543813)) (node (lf 8255266891) (lf 801717705861644300) (lf 8255266891) (lf 8255266891)) (node (lf 3309863) (lf 6567707499954620760076) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 119859854393420) (lf 1062970471492714564) (lf 270351)) (node (lf 12322920488879339945998) (lf 1080959575597105192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177961) (lf 1062972118612672548) (lf 16175177961) (lf 16175177961)) (node (lf 3195219) (lf 1062968268711362572) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 8707908114877520871436) (lf 90117)) (node (lf 188431) (lf 136350381572172) (lf 8707773038774536716358) (lf 188431)) (node (lf 16040714439) (lf 5100699688) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 1004410480183771174) (lf 7852679251) (lf 7852679251))) (node (node (lf 22541129293829) (lf 3506559) (lf 1044953870738718740) (lf 22541129293829)) (node (lf 1400875) (lf 1080943082922639376) (lf 1400875) (lf 1400875)) (node (lf 1117015867454570648) (lf 123151745384492) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933528) (lf 1004413780866187334) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1224988445433233416) (lf 837759151358033948) (lf 8707628905994274553894) (lf 1224988445433233416)) (node (lf 11363716797751741530132) (lf 1008889885857480728) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1925283) (lf 1008919572671742028) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 7748299118475156291592) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 138551552344108) (lf 9002902918560800620594) (lf 1253401)) (node (lf 12027736550504854511682) (lf 85765396987932) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726091) (lf 1004410478438940684) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 972858892767887372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3440993) (lf 747678905762365460) (lf 1204363)) (node (lf 6509830169) (lf 1080981571400237142) (lf 1044956073385853002) (lf 6509830169)) (node (lf 7718232147) (lf 1008908577555300392) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 1062942977796333610) (lf 2007157) (lf 2007157))) (node (node (lf 5033385995) (lf 783715955024183312) (lf 8707610890496253411364) (lf 5033385995)) (node (lf 1351104630041640972) (lf 927820693310439440) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8191345281055680184474) (lf 1135043453861691436) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 122610312101962) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570256915) (lf 1135014318951071772) (lf 8560235097389424853030) (lf 5570256915)) (node (lf 1107986125593821334) (lf 8264925054926368129048) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906709733) (lf 9150593980134220103758) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 747672308692598792) (lf 3211529) (lf 3211529))) (node (node (lf 972861642219094152) (lf 1080971124630487086) (lf 945863679390810168) (lf 972861642219094152)) (node (lf 14564253833) (lf 1080949679992504348) (lf 14564253833) (lf 14564253833)) (node (lf 68726792233005) (lf 1004393986301149204) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 6272640659568023879692) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 990889784488902676) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 1117024662070427760) (lf 1062977069904658536) (lf 88255274414894044026257412)) (node (lf 7852417045) (lf 1080981565829988392) (lf 7852417045) (lf 7852417045)) (node (lf 138555110105316) (lf 1099000916571226162) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 42333143965709) (lf 1080953530431176720) (lf 882795691481956388) (lf 42333143965709)) (node (lf 131403384971407) (lf 8043708236831480463376) (lf 131403384971407) (lf 131403384971407)) (node (lf 778327) (lf 131948912148532) (lf 778327) (lf 778327)) (node (lf 16980599029) (lf 127558315868264) (lf 16980599029) (lf 16980599029))) (node (node (lf 15944596496389) (lf 117660831105064) (lf 118758664765482) (lf 15944596496389)) (node (lf 12550824091) (lf 837753098675372056) (lf 12550824091) (lf 12550824091)) (node (lf 6912794663) (lf 738665112055087112) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 909801896486043656) (lf 3408153) (lf 3408153))) (node (node (lf 14698111123) (lf 138551552344116) (lf 129756868476984) (lf 14698111123)) (node (lf 43435877294091) (lf 8265069172313467502620) (lf 43435877294091) (lf 43435877294091)) (node (lf 7449960527) (lf 122610043224084) (lf 7449960527) (lf 7449960527)) (node (lf 3547567) (lf 9002812825677532119052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3473785) (lf 990899680093700116) (lf 4764803079)) (node (lf 1035927981061849222) (lf 702640709391581200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804116066455) (lf 5100699692) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 1004411581708681284) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 878304192119652376) (lf 8707773020082839044132) (lf 3154255887)) (node (lf 92487031319406406267060242) (lf 702645108243398680) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 942183) (lf 1135039055815114804) (lf 942183) (lf 942183)) (node (lf 974959) (lf 1099008066416705644) (lf 974959) (lf 974959))) (node (node (lf 1237015) (lf 5100634147) (lf 891810587452309554) (lf 1237015)) (node (lf 581699) (lf 9150593950447406153752) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 1044909887320743944) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490079) (lf 8707809033486695284744) (lf 3490079) (lf 3490079))) (node (node (lf 121506572230805) (lf 1008913531397734458) (lf 8707773037675025088580) (lf 121506572230805)) (node (lf 8634058124478159274122) (lf 113254932512808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 1004410480049553444) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342667) (lf 7748542315054057996300) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 6272631656766815633428) (lf 155655)) (node (lf 86441664369572614215221262) (lf 963883583041880142) (lf 1044956073117417542) (lf 86441664369572614215221262)) (node (lf 8781650092016033906830) (lf 131948911951912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 122610043371558) (lf 8255332435) (lf 8255332435))) (node (node (lf 9740061028098951421958) (lf 10939293740) (lf 1062970468271489044) (lf 9740061028098951421958)) (node (lf 102816082649227) (lf 819734300642869264) (lf 102816082649227) (lf 102816082649227)) (node (lf 12765696389844703002650) (lf 963883575726948396) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 136905574121688) (lf 122610043633734) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 79724190736521) (lf 85767007789084) (lf 9002812839971183280166) (lf 79724190736521)) (node (lf 31339772796967) (lf 783709901133545496) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929278100447367282850) (lf 1008926169741606988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 6125057697579801018376) (lf 3227907) (lf 3227907))) (node (node (lf 31338296188937) (lf 837765199141748782) (lf 972892980178993202) (lf 31338296188937)) (node (lf 98531217821735768159698950) (lf 927827290380140572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 945832893937762316) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 9002677717688710758412) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3539297) (lf 9002758786880050085908) (lf 1597587)) (node (lf 319523) (lf 1008926176385433690) (lf 9003074068540780544074) (lf 319523)) (node (lf 7718199315) (lf 113254932774952) (lf 7718199315) (lf 7718199315)) (node (lf 68727597867061) (lf 122607492333618) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476770955) (lf 878301992559493136) (lf 7305676355290286866468) (lf 11476770955)) (node (lf 1433647) (lf 1116971880478572560) (lf 1433647) (lf 1433647)) (node (lf 139103322218715) (lf 1008901980485681198) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 118761349439570) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 13086588968) (lf 1062968270456193062) (lf 12013707411)) (node (lf 31339772715033) (lf 927825091356950552) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443613413) (lf 8855446081551400173658) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 8707610875103090622472) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1135014320159031342) (lf 1062957271447273528) (lf 1269787)) (node (lf 1613961) (lf 8855256896282189807644) (lf 1613961) (lf 1613961)) (node (lf 110016824868412175078228012) (lf 81368088772628) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3506485) (lf 8707610877302113878028) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 882786895388934164) (lf 13221568645)) (node (lf 125355399856260) (lf 684626310882066448) (lf 1099005867192123496) (lf 125355399856260)) (node (lf 186924761907220) (lf 1117012562409111592) (lf 186924761907220) (lf 186924761907220)) (node (lf 8121147479) (lf 122608834625592) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000833945388945089052676) (lf 1135014318145765392) (lf 1062939679261130788) (lf 81000833945388945089052676)) (node (lf 1974447) (lf 8855401004873196158992) (lf 1974447) (lf 1974447)) (node (lf 1827031) (lf 1117005965339246644) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 134155385634932) (lf 16980549869) (lf 16980549869))) (node (node (lf 3556974613) (lf 131952334995496) (lf 1098971775351849002) (lf 3556974613)) (node (lf 16845856923) (lf 1008889885857775640) (lf 16845856923) (lf 16845856923)) (node (lf 15638257831) (lf 122604673761288) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 1044909887320424456) (lf 3522841) (lf 3522841))) (node (node (lf 8043618171440365453450) (lf 927848737836482614) (lf 134155183489080) (lf 8043618171440365453450)) (node (lf 99740291233317385855918146) (lf 8265105201110486532124) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 1044957719029415956) (lf 16175194347) (lf 16175194347)) (node (lf 3293509) (lf 118756651499532) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 7748524305053594992660) (lf 9597689991)) (node (lf 57727112241189) (lf 702640711807500304) (lf 57727112241189) (lf 57727112241189)) (node (lf 9076798002144061472918) (lf 131948911951916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295481) (lf 1004418178778546244) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892722831) (lf 1008895936929988632) (lf 120960775913508) (lf 13892722831)) (node (lf 1089973376418857106) (lf 8855139800492854706200) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106994141370981130044981282) (lf 1080963973643862070) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 6272523563778688778248) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 113260637044780) (lf 1062947375842525234) (lf 5838675991)) (node (lf 1630403) (lf 9298275989428408090648) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 1099000913752653832) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 1044956068956667912) (lf 3227941) (lf 3227941))) (node (node (lf 10537312397) (lf 1135009371618508858) (lf 8560235113882099269700) (lf 10537312397)) (node (lf 59928551661581) (lf 131948911886376) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723052) (lf 945846088077295652) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490125) (lf 8707773006888699510796) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 7305649324896429572116) (lf 1138821)) (node (lf 1237135) (lf 1008919579315667022) (lf 972892981789605962) (lf 1237135)) (node (lf 16175079631) (lf 927841584031383592) (lf 16175079631) (lf 16175079631)) (node (lf 16846332147) (lf 1098969576328912934) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268778629) (lf 734170311808974864) (lf 9003074038853966594068) (lf 10268778629)) (node (lf 1053944579064422562) (lf 963849490866208784) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510733439131) (lf 1080981565829988396) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 1062958370959122502) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940489) (lf 981874339434151964) (lf 1044926379994841126) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 927825091356885016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 1117024657037197388) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 7231862342004387381256) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 927848737299611694) (lf 1062968271261499442) (lf 10330428896601853558792)) (node (lf 1630405) (lf 1080949679992438812) (lf 1630405) (lf 1630405)) (node (lf 1941613) (lf 122610311593996) (lf 1941613) (lf 1941613)) (node (lf 3522861) (lf 7231862344203410636812) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 8560054943508725055508) (lf 1409359877)) (node (lf 1368227) (lf 1135026963804553306) (lf 1044956073922723922) (lf 1368227)) (node (lf 102158438020456222074355730) (lf 131948912148520) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389300) (lf 1004411580500721714) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11476885643) (lf 107212048007184) (lf 9002776810074652622884) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 9297978747454954586128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138553499295962) (lf 1080963973643681844) (lf 138553499295962) (lf 138553499295962)) (node (lf 14020102025499227619436) (lf 1044957723190165586) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 13086654504) (lf 8707908129171172032550) (lf 12013756563)) (node (lf 66524279119913) (lf 1080947480969248792) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443547813) (lf 9298276029010826690656) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 8560054936911655288840) (lf 3375377) (lf 3375377))) (node (node (lf 3959644179) (lf 13086851124) (lf 118760812396600) (lf 3959644179)) (node (lf 1908953) (lf 927827290380402716) (lf 1908953) (lf 1908953)) (node (lf 138554573168874) (lf 1004410478975811604) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473719) (lf 972870987395973132) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 118757188370452) (lf 11074183301)) (node (lf 56628540153895) (lf 6862873421732043227152) (lf 56628540153895) (lf 56628540153895)) (node (lf 103367511432038389123694614) (lf 1117024657037197352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 14967078968) (lf 7986667575) (lf 7986667575))) (node (node (lf 702640716170477700) (lf 107212584583192) (lf 972885282657959972) (lf 702640716170477700)) (node (lf 1466419) (lf 9150593946049359642640) (lf 1466419) (lf 1466419)) (node (lf 193520556818464) (lf 1080981565829988404) (lf 193520556818464) (lf 193520556818464)) (node (lf 1056891) (lf 129757339156588) (lf 1056891) (lf 1056891))) (node (node (lf 86321931657363) (lf 138551552344104) (lf 1044953872215113770) (lf 86321931657363)) (node (lf 16980074653) (lf 8043708241229526974488) (lf 16980074653) (lf 16980074653)) (node (lf 16577781927) (lf 1004411577682149384) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 7748515291257270468616) (lf 3440925) (lf 3440925))) (node (node (lf 10477894764999764770828) (lf 1008913531129298998) (lf 7453376426261984362564) (lf 10477894764999764770828)) (node (lf 99740291233317385788735498) (lf 9150666010240467468316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1098959680724262932) (lf 16040943823) (lf 16040943823)) (node (lf 3227975) (lf 1098955282677432332) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 990902978628632596) (lf 11208351879)) (node (lf 31338833158153) (lf 9150287701274697891856) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709622509721) (lf 1080963973643681836) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872528070710259515448) (lf 122610312052804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706439) (lf 89620666974236) (lf 1044956070835716132) (lf 13892706439)) (node (lf 64325255864371) (lf 783709901133512728) (lf 64325255864371) (lf 64325255864371)) (node (lf 1876163) (lf 8265123229802647207990) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 972854494452875272) (lf 1958111) (lf 1958111))) (node (node (lf 12282175639) (lf 119859854393388) (lf 7748515314347014651954) (lf 12282175639)) (node (lf 6778626117) (lf 85767007567900) (lf 6778626117) (lf 6778626117)) (node (lf 7315742795) (lf 1004392886252634124) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 9003074032256896827400) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 117658683621452) (lf 1062968272469459012) (lf 990878240020267148)) (node (lf 1695823) (lf 95662612267048) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 120957285687332) (lf 16175194349) (lf 16175194349)) (node (lf 3490127) (lf 9002956940865608237068) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 990882087907393556) (lf 1138823)) (node (lf 2214830105) (lf 1135020368882270286) (lf 120960776224842) (lf 2214830105)) (node (lf 1974417) (lf 1116992771199516712) (lf 1974417) (lf 1974417)) (node (lf 16577880243) (lf 1004411579963850794) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 89619861667856) (lf 7231871364596804927524) (lf 2885787659)) (node (lf 24741897609229) (lf 1134986279256424464) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410684874907) (lf 1117015860944044076) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 945866978798223434) (lf 16980599027) (lf 16980599027))) (node (node (lf 1543675923) (lf 1080953531236483100) (lf 972885282792177702) (lf 1543675923)) (node (lf 100617260679318) (lf 1116976278525018136) (lf 100617260679318) (lf 100617260679318)) (node (lf 7315693605) (lf 8265105228598277226574) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 8560027915313891016712) (lf 3416479) (lf 3416479))) (node (node (lf 119307280507029) (lf 981891932828155950) (lf 8707908135768241799218) (lf 119307280507029)) (node (lf 1777863) (lf 9297942725255005323292) (lf 1777863) (lf 1777863)) (node (lf 68727060930637) (lf 1062972117002059788) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457327) (lf 990882087370522636) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 7231925398996240449556) (lf 2483134469)) (node (lf 29140078370853) (lf 1117015863829921888) (lf 9003074072938827055186) (lf 29140078370853)) (node (lf 1089990970752647314) (lf 1080977167783411752) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 1062947375842844722) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 981874338628845584) (lf 972875387053162532) (lf 1155085)) (node (lf 11745419407) (lf 9297996761853464100880) (lf 11745419407) (lf 11745419407)) (node (lf 138553499295900) (lf 1080966172666970164) (lf 138553499295900) (lf 138553499295900)) (node (lf 1711436586065756268) (lf 1099000918718709842) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15944596496403) (lf 10939367464) (lf 8560090984400371990570) (lf 15944596496403)) (node (lf 11585104751532957909034) (lf 8264961083723387158552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7986815079) (lf 630578720997998600) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 972875385174114312) (lf 3490065) (lf 3490065))) (node (node (lf 10537361547) (lf 119859854393396) (lf 120960372588600) (lf 10537361547)) (node (lf 1044953874094915720) (lf 1116978477548535836) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7584211051) (lf 1004413777510744084) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 801717703244398604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1098959680723943444) (lf 1105927)) (node (lf 100617059360903) (lf 8264825971336519286800) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804250415255) (lf 963865983540641836) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130743) (lf 134148203733048) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771571798148) (lf 783715955561054232) (lf 9002893903664964468772) (lf 85771571798148)) (node (lf 63225878454323) (lf 9298275985030361579536) (lf 63225878454323) (lf 63225878454323)) (node (lf 15101305049) (lf 1080987063388209204) (lf 15101305049) (lf 15101305049)) (node (lf 1056831) (lf 1062977062656868447) (lf 1056831) (lf 1056831))) (node (node (lf 85772108734610) (lf 13086654508) (lf 1098999266766913578) (lf 85772108734610)) (node (lf 516151) (lf 9298122867041077215256) (lf 516151) (lf 516151)) (node (lf 66527500754985) (lf 118756383383560) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359007) (lf 8560199052099731406856) (lf 3359007) (lf 3359007))) (node (node (lf 1279038238836817932) (lf 107214866579514) (lf 7748542345840383574084) (lf 1279038238836817932)) (node (lf 1053962173398212802) (lf 3490021416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 1004400584444756004) (lf 16040714415) (lf 16040714415)) (node (lf 3162443) (lf 8560172032700990390284) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 990907376675209236) (lf 13356032135)) (node (lf 10920724715757726105608) (lf 819734300642836496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16711950553) (lf 1080966172666970156) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554793) (lf 1062972120760156228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9346855575561) (lf 783715955829489692) (lf 9003056033251550101540) (lf 9346855575561)) (node (lf 31339638464533) (lf 83567984312344) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892547) (lf 9150593969139103825978) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 6051198663690790535176) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 131954482479148) (lf 9002893911361545863218) (lf 12282159239)) (node (lf 125357547602052) (lf 1080949679992406044) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255266859) (lf 1004400582834143244) (lf 8255266859) (lf 8255266859)) (node (lf 3326247) (lf 666609714423037964) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 123156241842252) (lf 1098999268511744068) (lf 778273)) (node (lf 12322920488879339913230) (lf 1116988373152940072) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177961) (lf 1098968476817285156) (lf 16175177961) (lf 16175177961)) (node (lf 3277139) (lf 1098997065730392076) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 9003056020057410568204) (lf 286725)) (node (lf 516119) (lf 136352529055820) (lf 972892981521170502) (lf 516119)) (node (lf 13893165199) (lf 113254932578344) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 1004411579695415334) (lf 7852679219) (lf 7852679219))) (node (node (lf 22541666230281) (lf 3539327) (lf 1062968269248233492) (lf 22541666230281)) (node (lf 32438747504683) (lf 1116971880478474256) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794139) (lf 131948912148524) (lf 1794139) (lf 1794139)) (node (lf 136905708437736) (lf 945864779774967878) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1224996691971784716) (lf 878304192388087836) (lf 801731996895559718) (lf 1224996691971784716)) (node (lf 11363716796102272647188) (lf 1080947480969150488) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1990851) (lf 1117005965339246668) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 972858892499451912) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 95668450787374) (lf 972888582132416562) (lf 13745439023113)) (node (lf 12027664488512300269574) (lf 819740897712635932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726059) (lf 891789698409218060) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 990873291277369356) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3473761) (lf 7231871355800711905300) (lf 1335435)) (node (lf 6509830161) (lf 1117010368419266646) (lf 1062970471895367754) (lf 6509830161)) (node (lf 5839151123) (lf 1080966172666970152) (lf 5839151123) (lf 5839151123)) (node (lf 68727597867123) (lf 1062972119015325738) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 878297594512916496) (lf 6567806592340562624548) (lf 5033517067)) (node (lf 1351139264859291684) (lf 963849490866274320) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 9224371956933029675162) (lf 95662612316206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 1062960569982378058) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 2953117731) (lf 9002956955159259398182) (lf 5570453523)) (node (lf 31339772813353) (lf 8855220865286147522584) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443580645) (lf 8265123247394833252438) (lf 16443580645) (lf 16443580645)) (node (lf 3260681) (lf 7453232278088559411208) (lf 3260681) (lf 3260681))) (node (node (lf 118757524684948) (lf 1116988376039227438) (lf 118760409694264) (lf 118757524684948)) (node (lf 15637995657) (lf 1116978477548339228) (lf 15637995657) (lf 15637995657)) (node (lf 110016824881924623630630988) (lf 1004396185324437524) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309875) (lf 747674507715854348) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 8560090972305744085012) (lf 9463472261)) (node (lf 11074289796) (lf 1135039060579942512) (lf 1099005866923688040) (lf 11074289796)) (node (lf 7852302357) (lf 1117010363385823272) (lf 7852302357) (lf 7852302357)) (node (lf 2023543) (lf 107758515421240) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 1080971122617221136) (lf 118758262112292) (lf 42334217707533)) (node (lf 131403384938639) (lf 8265069165716397735952) (lf 131403384938639) (lf 131403384938639)) (node (lf 778319) (lf 136347495530548) (lf 778319) (lf 778319)) (node (lf 16980599021) (lf 129756868477023) (lf 16980599021) (lf 16980599021))) (node (node (lf 29139004497941) (lf 119859854393384) (lf 120957688021034) (lf 29139004497941)) (node (lf 16845856947) (lf 8264979098121896673304) (lf 16845856947) (lf 16845856947)) (node (lf 16040927463) (lf 1004392885984198664) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 945830694041878536) (lf 3424537) (lf 3424537))) (node (node (lf 12550627467) (lf 878304194132918326) (lf 134154915053624) (lf 12550627467)) (node (lf 58829979623499) (lf 8855364982673246896156) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960495) (lf 120956211945492) (lf 7449960495) (lf 7449960495)) (node (lf 3178821) (lf 882782497342423052) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 8560172037099036901396) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 702640709660016656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061571270) (lf 113254932578348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 909834883244310596) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 89620398833688) (lf 972892979239469092) (lf 5301739535)) (node (lf 837769598262853778) (lf 702645109854011416) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942187) (lf 1135043453861691444) (lf 942187) (lf 942187)) (node (lf 974943) (lf 5460866824533992112136) (lf 974943) (lf 974943))) (node (node (lf 1677910035) (lf 10939367468) (lf 118759201636402) (lf 1677910035)) (node (lf 614467) (lf 9298167903037351002136) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 1062924286098661384) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 9002956938666584981512) (lf 3522847) (lf 3522847))) (node (node (lf 10537361549) (lf 1080966176089964602) (lf 9002920942854914785348) (lf 10537361549)) (node (lf 59928551710789) (lf 117653515894824) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 891802892548751396) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375437) (lf 972888579582279692) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286727) (lf 3424599) (lf 6567779561946705330196) (lf 286727)) (node (lf 1269911) (lf 981897981551394894) (lf 1098999268645961798) (lf 1269911)) (node (lf 1843407) (lf 136347495333928) (lf 1843407) (lf 1843407)) (node (lf 8255332403) (lf 122610311807014) (lf 8255332403) (lf 8255332403))) (node (node (lf 9740061028098951421956) (lf 117660831105059) (lf 1098999265290518548) (lf 9740061028098951421956)) (node (lf 129205167055019) (lf 837748699420786704) (lf 129205167055019) (lf 129205167055019)) (node (lf 12765696389844702937114) (lf 981897974504865836) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056315) (lf 120959567388742) (lf 2056315) (lf 2056315))) (node (node (lf 9731956877) (lf 107212853313564) (lf 882796790993584166) (lf 9731956877)) (node (lf 65424767508519) (lf 83566373732376) (lf 65424767508519) (lf 65424767508519)) (node (lf 1876069) (lf 1080987063388209228) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 6272631650169745866760) (lf 3252619) (lf 3252619))) (node (node (lf 84626873552489231146975240) (lf 878304193596047406) (lf 9002956961756329164850) (lf 84626873552489231146975240)) (node (lf 14430101703) (lf 963856087935975452) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 118756651819020) (lf 16846250155) (lf 16846250155)) (node (lf 3375405) (lf 6125057699778824273932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 6567806583544469602324) (lf 7158066364012550996100)) (node (lf 352291) (lf 1080983768276009050) (lf 120960776290386) (lf 352291)) (node (lf 63228026216531) (lf 117653516156968) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121131061) (lf 882803388063408178) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 972870989006585892) (lf 13624254603)) (node (lf 25841409253391) (lf 1134986279256490000) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709890977949) (lf 1116988373153185838) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298289549712696230074) (lf 122610043732050) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 95668450738216) (lf 1098997067475222566) (lf 14161191059)) (node (lf 66524279136297) (lf 963853888912785432) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906676933) (lf 9150593986731289870426) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 9002758780282980319240) (lf 3244301) (lf 3244301))) (node (node (lf 1946378259) (lf 107214597963828) (lf 1098986069003108408) (lf 1946378259)) (node (lf 15638143173) (lf 9150404801462079504412) (lf 15638143173) (lf 15638143173)) (node (lf 1135039063399416036) (lf 81370236256276) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522869) (lf 765688906225369100) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 891794094777892884) (lf 10000375941)) (node (lf 125355399856260) (lf 684626311150501904) (lf 1099008066215379052) (lf 125355399856260)) (node (lf 1761367) (lf 1080987063388209192) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 122609640030264) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017446539126980612) (lf 702645107102547992) (lf 1098968476816965668) (lf 81000834017446539126980612)) (node (lf 16174669969) (lf 9298122862643030704144) (lf 16174669969) (lf 16174669969)) (node (lf 1827023) (lf 1135020364117164084) (lf 1827023) (lf 1827023)) (node (lf 16980549853) (lf 127558113624159) (lf 16980549853) (lf 16980549853))) (node (node (lf 29139004465157) (lf 131954482479144) (lf 8560172049193664806954) (lf 29139004465157)) (node (lf 1126002723126591642) (lf 1080947480969445400) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040911047) (lf 882780300131205128) (lf 16040911047) (lf 16040911047)) (node (lf 3244315) (lf 1062924286098341896) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 963877534855512118) (lf 1062977062656868408) (lf 1286173)) (node (lf 99739700883462732043010058) (lf 8855446047466539712540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 1062930883168428052) (lf 16175194343) (lf 16175194343)) (node (lf 3342661) (lf 120955674755084) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 990900779605344276) (lf 10134560903)) (node (lf 31338833174537) (lf 7600761199080276983824) (lf 31338833174537) (lf 31338833174537)) (node (lf 9076798001593970114710) (lf 136347495333932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 118760409915460) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222795) (lf 1008913529116033048) (lf 1044953871812460580) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 9150287705672744402968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 1116992771199696950) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 630578718380752904) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 113262784528428) (lf 1098976173398360114) (lf 5838921751)) (node (lf 1663171) (lf 85764860084252) (lf 1663171) (lf 1663171)) (node (lf 16712081641) (lf 666609717040283660) (lf 16712081641) (lf 16712081641)) (node (lf 3260709) (lf 1062970467466182664) (lf 3260709) (lf 3260709))) (node (node (lf 121506572181645) (lf 1135014320964337722) (lf 9002956971651933814852) (lf 121506572181645)) (node (lf 1495237412451287052) (lf 136347495268392) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657395039200723048) (lf 1004418176631062564) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359055) (lf 9002920912068589207564) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 7453223277486374420500) (lf 1204357)) (node (lf 1826967) (lf 1080977173353726030) (lf 990907380299087946) (lf 1826967)) (node (lf 16174932113) (lf 963870381587218472) (lf 16174932113) (lf 16174932113)) (node (lf 16443662547) (lf 1099000915765919782) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268844169) (lf 878285499884830736) (lf 6272640672762163413028) (lf 10268844169)) (node (lf 1053937981793255562) (lf 1008885487811002384) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003542139083) (lf 1008926169741606956) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 1062972120894373958) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187981) (lf 981891931620196380) (lf 1062940778772758566) (lf 1187981)) (node (lf 100617327796375) (lf 963853888912719896) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 1135039055815114828) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 7453223270889304653832) (lf 3318163) (lf 3318163))) (node (node (lf 10330428900450345598984) (lf 963865988708352046) (lf 1098997068280528946) (lf 10330428900450345598984)) (node (lf 14564253893) (lf 1116978477548273692) (lf 14564253893) (lf 14564253893)) (node (lf 68727060930667) (lf 1044912086343999500) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359023) (lf 7305649320498383061004) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 8707628896098669903892) (lf 2483101701)) (node (lf 1400995) (lf 1135026965952036954) (lf 1062970472432238674) (lf 1400995)) (node (lf 1089990970954113218) (lf 136347495530536) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028083) (lf 1004418177570586674) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 927831143100301328) (lf 801730897383931940) (lf 13624369291)) (node (lf 11745452199) (lf 7600896307069098344464) (lf 11745452199) (lf 11745452199)) (node (lf 123160135155868) (lf 1116992771199516724) (lf 123160135155868) (lf 123160135155868)) (node (lf 14020102025499227619436) (lf 1062964968028889170) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161240211) (lf 107214597963816) (lf 7231925411090868355114) (lf 14161240211)) (node (lf 66524279119897) (lf 1116976278525083672) (lf 66524279119897) (lf 66524279119897)) (node (lf 15369543845) (lf 9298276037806919712880) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 8707628889501600137224) (lf 3408145) (lf 3408145))) (node (node (lf 6107389979) (lf 113262784528436) (lf 120959835652152) (lf 6107389979)) (node (lf 1777801) (lf 963856087936237596) (lf 1777801) (lf 1777801)) (node (lf 138554371817700) (lf 891794096455729172) (lf 138554371817700) (lf 138554371817700)) (node (lf 3506487) (lf 990885385905455116) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 120956211626004) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 684626313297985552) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 119311441748167) (lf 1135039055815114792) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 127550328922168) (lf 16712130803) (lf 16712130803))) (node (node (lf 79174300680324) (lf 83565836787736) (lf 990899681167441956) (lf 79174300680324)) (node (lf 32439284441139) (lf 9298167898639304491024) (lf 32439284441139) (lf 32439284441139)) (node (lf 1585337444088922144) (lf 1117010363385823284) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056887) (lf 134155183489087) (lf 1056887) (lf 1056887))) (node (node (lf 86321931657349) (lf 95668450738220) (lf 1062968270724628522) (lf 86321931657349)) (node (lf 2072733) (lf 8265069170114444247064) (lf 2072733) (lf 2072733)) (node (lf 15503777959) (lf 1004413776705437704) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 990899679288393736) (lf 3473693) (lf 3473693))) (node (node (lf 10477894764999764770828) (lf 1080971125167358006) (lf 7748524331441874059332) (lf 10477894764999764770828)) (node (lf 129207314800843) (lf 9298239962830412316700) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 1099000914557960212) (lf 16040943791) (lf 16040943791)) (node (lf 3260743) (lf 7748515293456293724172) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 8707773011286746021908) (lf 13355835527)) (node (lf 57728185999397) (lf 9297861653864642740240) (lf 57728185999397) (lf 57728185999397)) (node (lf 16711885015) (lf 1116992771199516716) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164280) (lf 1044942872669577284) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13892968591) (lf 107212853018652) (lf 1062970469345230884) (lf 13892968591)) (node (lf 29140480991253) (lf 83566373699608) (lf 29140480991253) (lf 29140480991253)) (node (lf 1876131) (lf 9150593966940080570422) (lf 1876131) (lf 1876131)) (node (lf 137455464202462) (lf 990868892962357256) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 14429659287) (lf 123156241842220) (lf 972885283597484082) (lf 14429659287)) (node (lf 5167947781) (lf 927827290380107804) (lf 5167947781) (lf 5167947781)) (node (lf 7315742763) (lf 1004393985764278284) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 117660831105100) (lf 1098997069488488516) (lf 270363)) (node (lf 61028197556295) (lf 927837185984806952) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 122610311790628) (lf 16175194345) (lf 16175194345)) (node (lf 3539279) (lf 120960775716876) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 8560027921910960783380) (lf 1204359)) (node (lf 2214830097) (lf 981902379597906006) (lf 1044953874362597450) (lf 2214830097)) (node (lf 131956429406352) (lf 1135007169977434152) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315731) (lf 1004418177033715754) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 107212047712272) (lf 972868789983297572) (lf 5033271307)) (node (lf 59926403964965) (lf 819734300642934800) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003407855771) (lf 1135030259721961516) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 118760812568650) (lf 16980599019) (lf 16980599019))) (node (node (lf 1812111379) (lf 1080971123422527516) (lf 990899681301659686) (lf 1812111379)) (node (lf 135252212596902) (lf 1134990677302935576) (lf 135252212596902) (lf 135252212596902)) (node (lf 7852564549) (lf 8265123242996786741326) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 8707601867903835865096) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507017) (lf 1008901984982138926) (lf 9003056040948131495986) (lf 119307280507017)) (node (lf 1908935) (lf 85767007666204) (lf 1908935) (lf 1908935)) (node (lf 68727060930605) (lf 1098955282677751820) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506479) (lf 8560027917512914272268) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 7305712375291212873748) (lf 4630618117)) (node (lf 55528357437477) (lf 1117015865977405536) (lf 127558114541672) (lf 55528357437477)) (node (lf 8929206034056095482002) (lf 1117005965339246632) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138555110105330) (lf 1062972119552196658) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 15944059559947) (lf 981891930814890000) (lf 990889785562644516) (lf 15944059559947)) (node (lf 16040452263) (lf 1008885487811264528) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 1116994970222805044) (lf 1826911) (lf 1826911)) (node (lf 1711438235534524524) (lf 14765719647) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 1677893651) (lf 13086851112) (lf 9002812842170206535722) (lf 1677893651)) (node (lf 11585104751532957909018) (lf 8855256894083166552088) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047274567) (lf 1004379691844468744) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 9002812823478508863496) (lf 3522833) (lf 3522833))) (node (node (lf 12550643867) (lf 123156241842228) (lf 1098993765584617528) (lf 12550643867)) (node (lf 1663051) (lf 1134992876326453276) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 945837291984273428) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 990889783952031756) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006706695) (lf 3408249) (lf 7453367392674450538516) (lf 1006706695)) (node (lf 819750800901554310) (lf 8855121781696298680336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 135804116164807) (lf 1008901980485435436) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 134148203995192) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 878297595049787416) (lf 8707755005684329529380) (lf 1171471)) (node (lf 92487031319406406334308386) (lf 702645107438092312) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709958095064) (lf 1117015860944044084) (lf 123709958095064) (lf 123709958095064)) (node (lf 1007735) (lf 1099005860212703327) (lf 1007735) (lf 1007735))) (node (node (lf 83572884127876) (lf 100066497314860) (lf 8707908131370195288106) (lf 83572884127876)) (node (lf 516143) (lf 8265123213309972791320) (lf 516143) (lf 516143)) (node (lf 66527500738601) (lf 122610043125768) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408159) (lf 8707773004689676255240) (lf 3408159) (lf 3408159))) (node (node (lf 1279039888305586188) (lf 927843788759089210) (lf 972888583340376132) (lf 1279039888305586188)) (node (lf 981897982089117834) (lf 100059182366760) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 90166329278500) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195211) (lf 8707745985290935238668) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 3383707) (lf 8560235087493820203028) (lf 1122313)) (node (lf 10920940896786378440740) (lf 79169937801232) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15101272217) (lf 113254932774956) (lf 15101272217) (lf 15101272217)) (node (lf 136905775554777) (lf 1098986069003329604) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 18143082815497) (lf 878297595318222876) (lf 9003074047650059616292) (lf 18143082815497)) (node (lf 64325255864357) (lf 927825091356852248) (lf 64325255864357) (lf 64325255864357)) (node (lf 1892515) (lf 9298239979323086733370) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 6567707497755597504520) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642887) (lf 136350381572140) (lf 7453376416366379712562) (lf 14429642887)) (node (lf 1630279) (lf 1116978477548240924) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 76972189745164) (lf 7181262891) (lf 7181262891)) (node (lf 3375401) (lf 7231790286609372577804) (lf 3375401) (lf 3375401))) (node (node (lf 221207) (lf 123158389325900) (lf 8707908145663846449220) (lf 221207)) (node (lf 13893198023) (lf 1135002771930857512) (lf 13893198023) (lf 13893198023)) (node (lf 1974509) (lf 1099000915631702052) (lf 1974509) (lf 1974509)) (node (lf 3293523) (lf 1044956069225103372) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 9003074034455920082956) (lf 548869)) (node (lf 778263) (lf 138549404860492) (lf 9002956972751445442630) (lf 778263)) (node (lf 16040714383) (lf 119852807651368) (lf 16040714383) (lf 16040714383)) (node (lf 7986896979) (lf 1004413778718703654) (lf 7986896979) (lf 7986896979))) (node (node (lf 9740061023700435124228) (lf 107212047671312) (lf 1098997066267262996) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 1134986279256391696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 67626072694859) (lf 136347495530540) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905708437720) (lf 1004418178912763974) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1224996691971784712) (lf 85767007526940) (lf 7231925408891845099558) (lf 1224996691971784712)) (node (lf 11363716797751741415444) (lf 1116976278524985368) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1990819) (lf 1135020364117164108) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 990873291008933896) (lf 3195139) (lf 3195139))) (node (node (lf 31337759301641) (lf 819750800632234030) (lf 8560199075189475590194) (lf 31337759301641)) (node (lf 12027736546106338197510) (lf 837755296490553372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 1004411577950584844) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 8559955859918876213260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3490145) (lf 7748380189865518874644) (lf 1597579)) (node (lf 1335331) (lf 1135024766928781398) (lf 1098999268914397258) (lf 1335331)) (node (lf 7718264915) (lf 1116994970222805032) (lf 7718264915) (lf 7718264915)) (node (lf 68727329415221) (lf 1098971775352168490) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9597722763) (lf 89619861766160) (lf 765702100364902436) (lf 9597722763)) (node (lf 11068532857727317475340) (lf 1008885487811067920) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9224371956933029609626) (lf 1008901980485484590) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1098989367538212938) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 10939105320) (lf 120960775929894) (lf 10134659219)) (node (lf 31339772813337) (lf 819738698689445912) (lf 31339772813337) (lf 31339772813337)) (node (lf 15638241477) (lf 8855446079352376918102) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 972868788104249352) (lf 3293449) (lf 3293449))) (node (node (lf 118757524684936) (lf 1116999921649516590) (lf 120959432949816) (lf 118757524684936)) (node (lf 1777861) (lf 1134992876326256668) (lf 1777861) (lf 1777861)) (node (lf 110016824881924623630630956) (lf 801722103908155412) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391797) (lf 990883186882166796) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 8707664924895688933396) (lf 10000343173)) (node (lf 15302172834) (lf 1135043458626453624) (lf 1099008065946943596) (lf 15302172834)) (node (lf 186924762021956) (lf 1135024762163740712) (lf 186924762021956) (lf 186924762021956)) (node (lf 8121147507) (lf 122608700391480) (lf 8121147507) (lf 8121147507))) (node (node (lf 42334217805837) (lf 1116999919636250640) (lf 120957285367844) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 9298086833846011674640) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843423) (lf 138546787221556) (lf 1843423) (lf 1843423)) (node (lf 16980599005) (lf 134154915053631) (lf 16980599005) (lf 16980599005))) (node (node (lf 1946361877) (lf 123156241842216) (lf 1044928579018096682) (lf 1946361877)) (node (lf 12550758555) (lf 8855274908481676066840) (lf 12550758555) (lf 12550758555)) (node (lf 16577798375) (lf 1004393985495842824) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 118756383064072) (lf 3473689) (lf 3473689))) (node (node (lf 14698111115) (lf 100066497495094) (lf 127558113624120) (lf 14698111115)) (node (lf 50033081278475) (lf 9150512887853136592924) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 122610311659540) (lf 7449927727) (lf 7449927727)) (node (lf 3195205) (lf 891789696731381772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764917767) (lf 3539321) (lf 8707745989688981749780) (lf 4764917767)) (node (lf 31338833174565) (lf 702640710196887568) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191327264458147414166) (lf 117653515960364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 1004413780731969604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 107212584878104) (lf 990907377748951076) (lf 5301985295)) (node (lf 1089973376620322978) (lf 7895909108658213191704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 942147) (lf 927841584031563830) (lf 942147) (lf 942147)) (node (lf 909407) (lf 6051162634893771505672) (lf 909407) (lf 909407))) (node (node (lf 1677910023) (lf 5100822572) (lf 120958224891954) (lf 1677910023)) (node (lf 680003) (lf 9150666008041444212760) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 1062972116733624328) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 1044953869933412360) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230797) (lf 1080971125435793466) (lf 972892981386952772) (lf 121506572230797)) (node (lf 42336231399437) (lf 119852807585832) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 1004411579561197604) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391821) (lf 990902978091761676) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 738671706507608084) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 1008919572671741987) (lf 8707908146763358076998) (lf 1269903)) (node (lf 1974479) (lf 138546787024936) (lf 1974479) (lf 1974479)) (node (lf 7718199347) (lf 1062940778773078054) (lf 7718199347) (lf 7718199347))) (node (node (lf 84122371432583) (lf 123158389325859) (lf 8707908119275567382548) (lf 84122371432583)) (node (lf 129204361715851) (lf 79169937834000) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510733439179) (lf 1008919572671741996) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 122610312069190) (lf 8389615731) (lf 8389615731))) (node (node (lf 1187983) (lf 927848736091652124) (lf 118758396330022) (lf 1187983)) (node (lf 93694038668630720082395158) (lf 819738698689380376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315726437) (lf 1117015860944044108) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 6567779555349635563528) (lf 3260675) (lf 3260675))) (node (node (lf 10330320810210796666888) (lf 107214061273134) (lf 120960776028210) (lf 10330320810210796666888)) (node (lf 15503909063) (lf 981870486713892892) (lf 15503909063) (lf 15503909063)) (node (lf 15772246187) (lf 122610043158540) (lf 15772246187) (lf 15772246187)) (node (lf 3391789) (lf 6567779557548658819084) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3195235) (lf 765693304271880212) (lf 1089541)) (node (lf 417827) (lf 1080983770423492698) (lf 1062968273408983122) (lf 417827)) (node (lf 63227757748243) (lf 119852807847976) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727329300533) (lf 882803389875388466) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11476787339) (lf 878304191582781456) (lf 990885387516067876) (lf 11476787339)) (node (lf 61026049810471) (lf 8855256889685120040976) (lf 61026049810471) (lf 61026049810471)) (node (lf 139103053766813) (lf 100060658843700) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 122610312167506) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 107214061027368) (lf 1044956070969933862) (lf 12013723795)) (node (lf 66524279136281) (lf 981868287690702872) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676901) (lf 9150666047623862812768) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 765686707202113544) (lf 3293453) (lf 3293453))) (node (node (lf 3959660571) (lf 102265520603188) (lf 118760543928376) (lf 3959660571)) (node (lf 14564237449) (lf 7600896313666168111132) (lf 14564237449) (lf 14564237449)) (node (lf 1135039063399416036) (lf 122605479067668) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 7231889365801174908940) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 909808493555810324) (lf 11074117765)) (node (lf 1368103) (lf 684626311687372816) (lf 9003074085033454960744) (lf 1368103)) (node (lf 12618104422856248672278) (lf 1117015860944044072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896983) (lf 14967046200) (lf 7986896983) (lf 7986896983))) (node (node (lf 81000834017453136196747268) (lf 878287699444989976) (lf 7453367401470543560740) (lf 81000834017453136196747268)) (node (lf 1974417) (lf 8265123208911926280208) (lf 1974417) (lf 1974417)) (node (lf 1843297) (lf 981902372551442484) (lf 1843297) (lf 1843297)) (node (lf 16980484317) (lf 127558315901032) (lf 16980484317) (lf 16980484317))) (node (node (lf 3557007381) (lf 136352529055784) (lf 8707746001783609655338) (lf 3557007381)) (node (lf 1532061) (lf 1116976278525280280) (lf 1532061) (lf 1532061)) (node (lf 16040911015) (lf 1004410478170505224) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 1098953083654176776) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 981891933365026870) (lf 1099005860212703288) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 9150593952646429409308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 1062972117538930708) (lf 16175194319) (lf 16175194319)) (node (lf 3162439) (lf 1044912086343680012) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 9002902902068126203924) (lf 11208302727)) (node (lf 57728185999399) (lf 8264843985735028801552) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101272279) (lf 138546787024940) (lf 15101272279) (lf 15101272279)) (node (lf 13872528070710259515496) (lf 122610043617348) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706443) (lf 1080971123154092056) (lf 1062968270321975332) (lf 13892706443)) (node (lf 31339638579237) (lf 9297861658262689251352) (lf 31339638579237) (lf 31339638579237)) (node (lf 1925349) (lf 8265069186607118663734) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 7231754255613330292744) (lf 2023663) (lf 2023663))) (node (node (lf 10268893331) (lf 117658683621420) (lf 7305793456577180106802) (lf 10268893331)) (node (lf 1728707) (lf 85765396955164) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 1004384090159480844) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 1098999264485212168) (lf 3309861) (lf 3309861))) (node (node (lf 14832345237) (lf 113260637044812) (lf 120960776175684) (lf 14832345237)) (node (lf 1495254455082893324) (lf 138546786959400) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1657395039200706664) (lf 118758262431780) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3408207) (lf 972892977628856332) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 7748371182666264117268) (lf 1335429)) (node (lf 1826959) (lf 1117005970372755534) (lf 8707809069770579001418) (lf 1826959)) (node (lf 1974497) (lf 1008906378532012072) (lf 1974497) (lf 1974497)) (node (lf 16443662515) (lf 882798991828877354) (lf 16443662515) (lf 16443662515))) (node (node (lf 684626317392527492) (lf 734172510832263184) (lf 6567788577942053109796) (lf 684626317392527492)) (node (lf 1053944578863022218) (lf 1080943082922672144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733373595) (lf 1080983764853276716) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 1098987168514957382) (lf 8255332411) (lf 8255332411))) (node (node (lf 1187977) (lf 1008895937198424092) (lf 1098969576328593446) (lf 1187977)) (node (lf 135801968418983) (lf 1008889885857513496) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 1135043453861691468) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 972867688592605192) (lf 3326211) (lf 3326211))) (node (node (lf 10330428900450345582600) (lf 963877534318641198) (lf 1044956071775240242) (lf 10330428900450345582600)) (node (lf 15637995717) (lf 1134992876326191132) (lf 15637995717) (lf 15637995717)) (node (lf 62129722712109) (lf 1062926485121654796) (lf 62129722712109) (lf 62129722712109)) (node (lf 3408175) (lf 7453223273088327909388) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 9002776801278559600660) (lf 4630585349)) (node (lf 1466531) (lf 1080987066810892384) (lf 1098999269451268178) (lf 1466531)) (node (lf 981902380672499858) (lf 138546787221544) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 120958225211442) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 927848735286345744) (lf 7231925407792333471780) (lf 13624500363)) (node (lf 11745452175) (lf 8855274904083629555728) (lf 11745452175) (lf 11745452175)) (node (lf 1135030266232520860) (lf 1135007169977434164) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1711438235534573684) (lf 1062972121699680338) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 14161436819) (lf 102265520603176) (lf 972875387455815722) (lf 14161436819)) (node (lf 66524279021593) (lf 1134990677303001112) (lf 66524279021593) (lf 66524279021593)) (node (lf 9003074085041038983332) (lf 122605479125012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440913) (lf 801715504221143048) (lf 3440913) (lf 3440913))) (node (node (lf 85232590957988797898440714) (lf 117660831105076) (lf 1062960569982206008) (lf 85232590957988797898440714)) (node (lf 1908873) (lf 1008892084881031196) (lf 1908873) (lf 1908873)) (node (lf 138554573168868) (lf 1004411578487455764) (lf 138554573168868) (lf 138554573168868)) (node (lf 3522871) (lf 8560054939110678544396) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 1044916484390191124) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 7600743184681767469072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804250415315) (lf 1135043453861691432) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130791) (lf 129749620613176) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771571798154) (lf 89620398571544) (lf 8560172045895129923620) (lf 85771571798154)) (node (lf 63225610018867) (lf 9150666003643397701648) (lf 63225610018867) (lf 63225610018867)) (node (lf 1585337444088922144) (lf 1008926169741606964) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056879) (lf 134155183489119) (lf 1056879) (lf 1056879))) (node (node (lf 702645114753925252) (lf 107214061027372) (lf 1098997067743658026) (lf 702645114753925252)) (node (lf 16912957596) (lf 8855364980474223640600) (lf 16912957596) (lf 16912957596)) (node (lf 1908841) (lf 945830694914506760) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 8707745983091911983112) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635348) (lf 1135014320695902262) (lf 972886384317087812) (lf 1279039888305635348)) (node (lf 120410416439435) (lf 9298275991627431346204) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 1004393987374891044) (lf 16040911055) (lf 16040911055)) (node (lf 3293511) (lf 972885281047347212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 9002920916466635718676) (lf 11208417415)) (node (lf 57727112224777) (lf 79167790317584) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564384921) (lf 1135007169977434156) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070710259417144) (lf 1044957722250641476) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7600842263877932630150) (lf 89620667007004) (lf 1098999266364260388) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 819738698689347608) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925351) (lf 9150666024534118629430) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 8559919828922833928200) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 123158389325868) (lf 990899682106966066) (lf 12282159251)) (node (lf 11953940561512599404548) (lf 963856087935942684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960491) (lf 1004396184787566604) (lf 7449960491) (lf 7449960491)) (node (lf 3260711) (lf 6272559594774731063308) (lf 3260711) (lf 3260711))) (node (node (lf 270359) (lf 119857706909772) (lf 1044956072983199812) (lf 270359)) (node (lf 43435743043599) (lf 1008901980485435432) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974511) (lf 1044925280483532836) (lf 1974511) (lf 1974511)) (node (lf 3162451) (lf 1044953870201847820) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 8707601874500905631764) (lf 1335431)) (node (lf 6509830173) (lf 1008923975214694486) (lf 1062968272872112202) (lf 6509830173)) (node (lf 1728595) (lf 102259682132008) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 118758665084970) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033287691) (lf 89619861700624) (lf 990883188492779556) (lf 5033287691)) (node (lf 59926403964941) (lf 837748699420852240) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003407790235) (lf 1117024657037197356) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 122610043666506) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 8560172046994641551398) (lf 3422724115)) (node (lf 135252212596886) (lf 783709901536215064) (lf 135252212596886) (lf 135252212596886)) (node (lf 7852564517) (lf 8855419053356566134862) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 9002749773083725561864) (lf 3383707) (lf 3383707))) (node (node (lf 119307280490633) (lf 1008913530592428078) (lf 9003074055346641010738) (lf 119307280490633)) (node (lf 1630345) (lf 963856087936040988) (lf 1630345) (lf 1630345)) (node (lf 62129722466349) (lf 738671709124853780) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522863) (lf 8707601870102859120652) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483200005) (lf 3178861) (lf 7748434233061047418900) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 1135030262339436640) (lf 129757137797228) (lf 88255274378863047984037892)) (node (lf 7852417093) (lf 1135020364117164072) (lf 7852417093) (lf 7852417093)) (node (lf 136355885498596) (lf 1098976173398417458) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 42332338626571) (lf 1008895936393117712) (lf 8707664933691781955620) (lf 42332338626571)) (node (lf 16040452239) (lf 1116971880478769168) (lf 16040452239) (lf 16040452239)) (node (lf 794719) (lf 113254932774964) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 14967079128) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004465171) (lf 113260637044776) (lf 882798990016839722) (lf 29139004465171)) (node (lf 11585104751532957843482) (lf 9150404799263056248856) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047274535) (lf 666607518017028104) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 882780298319167496) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 123158389325876) (lf 14765719608) (lf 14698127515)) (node (lf 50033081294923) (lf 7896134290838605381660) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 1004418175557320724) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 8560090967907697573900) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543577607) (lf 3424633) (lf 7748515297854340235284) (lf 1543577607)) (node (lf 1035927981531652258) (lf 9150269686876188377104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118211661586583) (lf 100059182432300) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 134155384815672) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973579) (lf 107212584681496) (lf 972888581192892452) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 702645107706527768) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 843877) (lf 1135030259721961524) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 1099005867393450088) (lf 1007727) (lf 1007727))) (node (node (lf 85771907383428) (lf 102265520603180) (lf 9003074050948594499626) (lf 85771907383428)) (node (lf 1597507) (lf 8855419023669752184856) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 120955406639112) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 9002920909869565952008) (lf 3440927) (lf 3440927))) (node (node (lf 86322065875085) (lf 927848738104918074) (lf 990902981849858116) (lf 86322065875085)) (node (lf 1053955576127045770) (lf 102258474057768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 122606552809508) (lf 1974385) (lf 1974385)) (node (lf 3244363) (lf 9002893890470824935436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 9002956945263654748180) (lf 13745036271623)) (node (lf 10920940896786378440712) (lf 927820693310341136) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 136904298930329) (lf 117653516156972) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775456473) (lf 1099000917779185732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10035172900632860393480) (lf 107212853116956) (lf 765703199876530214) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 963853888912687128) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990891) (lf 963883575726948428) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 666607515399782408) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429905047) (lf 136352529055788) (lf 972886383109128242) (lf 14429905047)) (node (lf 56630687948871) (lf 1134992876326158364) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 122604942196748) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 7453151215494289850380) (lf 3424553) (lf 3424553))) (node (node (lf 221199) (lf 131952334995532) (lf 9003056050843736145988) (lf 221199)) (node (lf 16040714443) (lf 100059182432296) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 1004400584578973734) (lf 1974505) (lf 1974505)) (node (lf 3375445) (lf 1062970467734618124) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p37284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bbe02292eea5ff04a48e292ff008e4c0297fc0710252471427a84f325fe00b2980c44520a54bfe222905325fb10fc09691b8a5f715d414f85a8a5f313d40248244a5bb0a5c8a1410b83d6001c08580d080e313d4008824500e2431401d92dd1f954bde297852d218a010c8d252f581a2077c10c52f380da01ac96bc347043101c603892d7218a004427a8244a5e314341bb87c50e0a20b42758605259b4b348b252ef82260352976c3770b564bae3e492e990b22102973c2ab01f24b962ef82d0a5bb01b403580111c9e044406881e504314b5e037910f045601b4035801d0252471428684f509e2393c135824105ee45941758343043108fe1158129238a143427a84ef0a6a14b486291c304d608fc120829d25230bdc96e914280e301c48d7805b003a4b5c8d2929125c714d48625291803a016c03891af25ae469429691c30ece1c14416877300de443c115853d06c604a48e2850d09ea13c4135825906124a448a1857509d618141749164a5af1d9c38287cf0a7a0d8c09491c509e613c41c4844d087e10e48dc529189de13d403891af0a7a01bc88787670e0a1dcc02d822b04d6095c1558294825314ac8e1929125ae4a4429990c50a62469402182290a56470c28684f509e613b472781290486495c1358277221e3d1c03792bf04c2450c15d92e120a60bd48b292e3005a04dc22091b8a5c715d41b0850d09ea13c400a804505d63f2c19c83eb01360a241bb92c1a5821e0a970c4f509e6011c96fc007005904a69488533218a14c48d28043045214ac8e1850d09ea13cc2778e4f05420a747e59143052a0a5c15a82b70682443c8b2826b04820bd4829804d03d604a406892610222069a96ec2970682459295fc4f509da09ac95f52918a66431429891a500860d8429591c30a1a4b6c1bb8533218a14ac8e192bb0132006c29891a5008608a428684f509da1f143e587050e2a1e0c3b7925704d6443c13082b505564a448a152db87ca0fac8d980ad1f954b5e3b787150f961d9c38287cf0a66431429891a500860d8429291c10a1a13cc27792d720a60ddc1f283eb236646fc7e581ed009a034c0898f4707be4b661f983fd235e14f40318386a5af1dbc38a87cb0a66431429891a500860d8428692d723660f941bb52d78a62469427984ef07c2110496952d588864b4e8df848f23714b4686282a10b2600ec8e282290a1a13d4278837107d614dc96992d12556090c8b2905302560bac19c83412286026c2ba82890f061c1441f86310b554b4e1f5836109e613c43b387050fb6111421f9053237e46e4096843b090a123c8d9809d0ae60f42968c22f0a1a14a429290c5238a0a8417b8242a59f19940bf831ea59b13d427892cb86820baa964c29f0536470c29790c4a58f46e4962c48f08754b0e3ed92c190d21f1295fd10f257b0ad413052bb853a0a848a180ab1f954ae601e822d0536148411f52b786c2111482980230026393c1bb803d006e46fc7e58f4703da029c95ac1592567066410c52b18a0a13c41bd52ad8c3e1aac17552ab8a3e0c0412152a78cca05fc234529b843e4a5610584d50eb621f440f52938eda1cfe423873ea51f19ec37a528b82d6192c0ca867725071d244148864a5031a7c25241618a52091a0adc161002a056a80ac0ab01a119fe33f86f4a0270db42c780b707bd1f7628585dd0c261bd23e8c0ab0f0b0ad414a412982ae001e09481270431001607c8005000e1e149408369005e036c1bd8035006614b40f5901e8f0b4aac00342498ac6020e94d8772800f00dc01a803125264a2c1188037006200bc7ee852f04910016071808301ca03e494a9281255a4a0c953850f006a00cc01780d5015602b480590150726404c29e928f0f9e1f443828709106e1e143ee8561000a167c00352af899a176c20552ada50200d401992ab254e0ea480e525b846e496a955d281250700dc01a8033254e4042003c00700064a0a3bdc5290a6647fa38cc7190ef54aa63bc87d7903a1f5a953c02f03d6036a952c6e90bda21ec951c87d10914a8643487daa53f1c143e7529d8f9e4a6e43488368fd321443f4527786d249da94cc8690f054a5e011815ea52b4a040188035006e4a4e7c983a71f3100160028003252315d414347fb82ea0862388c7110ff54a3e0038001251b14f41c3528b805e4a2629a824ca50f1c2441c47a38e221e8a942c7090fa14a0e2b983cea50300bc93a527f8a52093293ec36906f549ee2d587db10d220fa3bac86b0ee949e629485350a5e47f293bc53106f51c6e38d875103a549d61188244a4e704ac0af47e18e2a1f82938c6fd0ce549be3c888510ea949b643487728f0f21643c3424d84620932935c53f0ac549a6096815ea4cf088c25f808509ae49960848739904a16de428873882fb05e40be802c8b6716dc27785b2a4c705ec0bb802ca4c305c40b7802ca4bf1a7c0df84a4a4bb01ec131471f8f7221f4436471d8b821c0426080e3044a135c40f88250e3e1c744088739109e123408283e90bd5190e09582e881ff030407f463d8c8613c431e42c184660b04148525b8256185c1745259a34e0f9c8da51b782e6069a8d0d259236e0fac8d0525987d20f9c8d55257845208fa92ac07300ee0862929c04d02bd3b969298ee5006200d47ba4ee5a4a63bec01d8ee4a4a700cc01c803f1dcd494691f83eb1fe9) (ReplayFast.packedGroup 6 0x469429191c309ce01c48e0876f0e2a1f2c29391a50a520d8486280430a1a0dda273c3e523664b6c03891c10a4e469429284e7238913a603891c10a4e469429485250a46470c9688fcb218a471418082f720a6459411fc12b025301340f5815e821701c48e08527234a14a48628043045214948e285232386143427a84ef24ae090414e92bb252101c628684f509e204a48e280711e8e13a431290c5045209dc085910f0a7e018496587050ee60964184823f04820c0417b90530c86459211fc7690e121c8c41c8782821701c47a38625218a09dc274850d257214b48e1878524ae1dac38688410e5a1d9c38287db021646cc2b98365257a450c052823f0d5e46fc9698fcb07d20f440678485039a12e2969c05103e212ec20c80da847f15cc2d583e9237e3f2c08a8051047d4b3608a80d4a57b01c47a38625218a09dc274850d257214b48e1878524ae1dac38688410e5a1d9c38287db021646cc2b9836509ea13bc3e88fcb013a0fa406783d10b5646fc0e684850d5e12e23c2c4f509de0a7495d878522854ae60388f470c4a431413b822909d204a48e2850d09ea13c48d292cd257a090418082f720a6459409582eb05d20d040bf914325723f2c02681eb25a54af696680711e8e469409484e9021646cc1b291c50a1a1dbc38a87cb06ee0f9c222843f257a3f2c8df9053237201340f692fd08be4b4e0d38158a59b469409491c509e613c4222843f20a646e497e8438a59708a43b38837048218b42b152bd80e2155c1dd4783845614fc138806104ae021c97385608c4b01c47a38535234a13a408591b306ca143429791c307ca0ddc3e4870d10821f1c38487230f8a1c143c187730ae618942d285df257a443c115853f04e2018412b808725930aac962c0f905a14af627a824500224af2312c0711e8e14d48d284e9021646cc1b2850d0a5e470c1f283770f8e1c2441c87c50e0a20b42ab8129238a189488792c5258f01ec1dd52c58a1a04a48e280711e8e13a408591b30a5e470c29a91a506ca0f941bb87c50e0a20b43e3870910721894887878325791896115853f04e24c043128562a57b14bc8e1857309ea13b41228261002a013c15582b5257a3f2c8a1809d25920a1a3e7c417186113a601b803525c64692085c10b09e613bc2748363235e0ff41ef44e9821601c47a38129238a143427984ef09d2469429a852d218a470c13b83df258a3f2c02887cf0452090418080d903d6414a962c2770542495c3e7c7670e0a1f3c96c52b7a5d21daa274c129238a111421f9053237e46e409692c689cf13cc277843f25a60f82085c129238a008c08591a5258e46fa272c27724ad042e0388f47015a3f2c01880b722864b2411680230252471428685350a5a43148e182770aea495c3b38705105a46fc08591b906ce180c275853d072646ba085c4f309e24b12038c07107564692038d1bf02524714038802302164b1c8d944e3a53e1f12085c0710026042c7e58113047f07c406d410b8252471411f860522ca13a427384e509c601c404c80230a1a13d427883e702164adc8e187c50e0a1e0c9659143053e0a2419c82eaa59700f4978423f847e4afc8e152c789e613c421f92c6a57f46fc95ac5fd25571b3c2d9410b8a1a04a48e280710a5a469495b87cb0e2a1dbc3e4870d0e5a14bc862822925ee008c00d84f509e24aac8d9810b22864afc12082f725964592085c7cb0e2a1dbc3e287050f0614bc86282290a5a469404c801b09ea13b495c829b0afa09ac143810b221d4aae11480990046004c72780b7016a02c48a1829b019e4aac0e692b520a508fe0388129238a143411f90c50a6a46941b092db256e1f14382882d259a46cc05b9143045a15d4275853d073e46ba95bc36106ee00f47e580a9256d4b362b98071047e431429a91a506c2008c286882d073e46bc29e84eb257b08b411792cd228508fe2c981290aae08e41d5853682170aac13040718252471428684f509e613bc03892f9218a08a497f91a50a5a012c8e1802d0216414c01f92e1257a443c29f823f0ece1c1441692d526030d942b984eaa57b04a48e2807109ea13cc97c90c526024bfc8d2804b005a4b840859053007e14b48e182290a1a13bc27692bd257e09848a182ab0aea0a7412187670e0a1e0c14380a525ab4b548d952e18c0618148dc813722c94af697c90c50216414c01f8129238a01c498082290a1a09043b38705105a4bfc8d2852d23864af48a1857525c246cc1b284eb0a7a4c1a970c4f309de4b5696a83e0a57b01c427a84ed2579042e03884f509e604a48e292f9218a4c0497f91a5009600b408c852d238608a428684ef02564594302810b0ece1c143d082e106724c148a1829925c20ad488752e189de04a48e2807125f2431498084f509e64bfc8d2804b005a04ac8b2811904521814286852d23864b8408587670e0a1e841708339260a450c14c82ab0ee614fc12b8069260f0e648d75305a5f243141148129238a01c427a84f326024bfc8d2804b005a04ac8b286050232143429691c302161d9c38287a105be0c2409691b9105a0d9c276857509d614fc131910ea5bb13d4277829d25b9042e727930302163f2a970d2f9218a01c427a84ed1c9e09ac887826105764b82981c22900760a84121530189ea13cc18082f720a64594023812b00594bf609492fd2389)) (q (ReplayFast.packedGroup 6 0x6da007c717001d1c4e389800e8e1f1c3c007470b8e16003a383c707001d1c0e381800e89af087c25f84d7104221c43a881af03ae21bc34a86b7103e21f43dc82f906794ee602a927c867b0d6419e433f86b20cfa245c4c10915113e261844e88a7130c2294451898611421fdc4c507f50f361b283cc87a30d941e843cb86ca0f2a268c4bf09a1134e25f84d2a73708d49cd437b86d20dea9cac4c927294a062649280a6a708cc9a9536386d24d8a9b4c23526d14d761b7935c848b08c412253b7844a4c3a992c57d26494b861b692e0a5c70db497152f98c424be241cc36d10714c0e28d9302a55b08dc956472386b21c8a0b0c23102c14aee1b692ba8e0b0d8c38252b180a24ac292fc4af24bd1dee29a877aa76b014c93a42478462091a205c4cd08150a4611a8290852b08d414a4293846a0a4a250c4c909410f8e1b683e287bb0db41ee43db86da0f6a321c2370c8510d61b7843484c708cc131425f8466097a132c23304c90a5e11a8296858302bc16042e5846e0b92174c23705d110f61b7843c886f0dbc21b425d84660972236c4cb08d911ae265846a88d3132c23442ed846e0bb2173c23705cd0bae11b82ea853308d414c439186d60e421efc36d07bd0f861b683e088770dbc21d446589961192233c4cb08cd137626384dc8953132425444a589921292251c4c90945129e26484a6a7270dac9c9536d88ee4db29b2c52f0f094d461b79350a67f08d499f45098a124d929d9c53304954a9e26592a68e1b08dc38653b180aa49da9d7c5250c754eb60f7815aa75706449d4c8230e8b21843a253a7843a030407f81ff03a54e9692e82630a960eea9d1c2c905962aac67080850b3a3d323aec75d04154e860f08218a73f14942b7939d89f218ea3bfc8610efd44960ba91250345203e414880e8f6321843d8512180e60862812d02522414e6e15b80af05294e662a9854b0d090dee296837aa72f11f40d35395838e4a02963c06f258d0b1637a82c504314e4e03d8555072103c607880ed00594e4600c84f30499479e27d802104c1446632d907982e60c7a813d027088610fc8305027a0f211148f3443986de10e2812d025204e111488c5025888610fc812536d82ea4db29c7c1af03ad4e3622191e8a3d7111422191eaa7171bfc261938508422044409887d10e2207c40584d503ee113a9c4c6ff270f4de410f882b03ae1d663e18758a70b06d434c842109154e0e0608c5b03a94d2e9a590d489b312fc26c53818b9a172c285537f82e60c6a9bec4bf0dfe1354337937b9046217e430885ea6f312fc10f84d4a6ef152c2b7537580de011c04b5373856a0a4a7f6c3e507d63fb202bc53500ad4dc684691fb088248da9b7c6eb0da110e63108438a6db132c330838f08d54496265925d26a619842355121a056449422091209d77375475d84411cfd10e609b8438a6d70eec1fe8390a6d30db42c7850aa6cf013480a536589f600841314835898e20d29b1c05106f54d8610681a0906b11f426e478b8aea026c2758287106a1f043c5535f842a06829aec12d08754d6e00c8021012d4d669a79352a6af007404b53558996131c241535380de098a9a8c4c9099610d29a7c5530a9e1bd216fc22f05bd4d361b7812d08714d2e80d844121cd4d261b78438a68f14f40318563268b02249a1c83b0e4f207439352a38466152c12f4795a5461e529a0c0e305654cfe2c780b7052d4cf637b862b0d6d4cee2898562a67317642ea850aa66f08b404d8288a66b0eec2018390a6672b4c0608bcea6633f2c0c48f829fcf338466c931719c93f667f38fd907ca3ffa997d2990e554cb63758688a6571be435b53298c26185c1a6532787ce47e2992c22d014a0a223e5c81d0f954c8e10681a6848b013c12253218d9a18f202bc05704993d867b08f6f087e3d5298fc4f709f21ab292ec55524b94c760a781d6a637148c2a592bca63317041ae80e305614c5e37c86930b361ae498ac5eb262721bc438884aa62317042ce85eaa61f12fc38084d6a61b146c2ba822d01364c0c14392990ecd4c2e95e86f4a6130dac26684cb07214c1e16380b101ea0f7a982c0a5050d1e8643487a0a6034c042ce859f1a214c06641859b1939092e118805304954bfe97f851f0a36480297fd0d90a2e436a97ed09d04da431297cc13708790c461ad8310a5ef042c3e352f3806e0dda978c36b00ea03d41c852e3815a0f72970c1bf03760f7296fc87d0f294b7625f84d703aa4b6e41092d990e21d4296ac175034d1e0e3268782a5a71c0425f85bf07f617b4968d2a30fd94af634e869b0a15036e2c385dc81af035c00980da84c308cc13052bb815a0f7a92ec23324b94ae62c583df07b60094351850a98b707fc0824a9395260b2462d529183621232435c5c10bd921062e08251056520e605683e0904f148c2c185b08fb720a44134785809e09323c1c35b04a21704159820306251dce02692de8e471a640da833c8e2b132435586f48e1b188409b82e88e13145412047058a8601a41c44625a4ae13a604384e78ed2042e435872280e3143403891c10a52149c86291a50452010c273810b09d2090a085c071238214a486285232386149429391a509ce042c9688fcb09ea13cc2778e4f053a4aec3c292dd2286443c14a834704d20adc7a3804525e6044410c9261012d139e03891c10a4e) (q (ReplayFast.packedGroup 6 0x72435584a68bdf051c0eb45e98bde1b5c2f440ff998a338407f8cdd0e0232d46728c0d043e136441092d927cd32d6380859b09a22cd64108825108e213c66c40ff998a03fc59a8c0d86aa2e9259ac419155608740618cb50e6a4b641a893e5197903fe6708cc501fe303467286f90b36332c9df8fe7166a0d3c63685b3197a1a5435c8875109e10641da82d10bde09d49d14cd98d721b7c2f540ff81fe0d5466c4f078092093266ccba519b2337410f80ff1e0e2aac1a8926f18da32f467080c1035e4fbe9db92db03b149be1a882cb18da32f465480c1035e0a140ec926f05454fb63ed879c9e0f2e9466c8cdd043e03fc662835118da32f406381af03b21d543c882a90b3e3c1a9f5c0e507f14fa69ea85eca7cf0d446368cbd018e4f960d781d8a7c7076496d84d89e0f0b3c6704cd9974a3c1c07f84191556336441a53e18d3e129a66cc21d0956331466c80c3036207643aa85b7196b103465a8104a7bf1c0c3e25341a5b21d0a783cb3501fe303420c8aab010a2cd45d2815b028e3c1c20c8aab043612ac6628cd9018606c40ec87550b6e4d029eec203031d3c1e26e83b51e0d4f6e0ff833ea7b306c4349842109154f5e2df85eca7ab13649e9c7db10a54f463f68732a79f172415953cd8a964d4a9e5c1070e7a17b29e4c1d902124f1e2db8754a78b203422753c38426069a9c2c4d91ec71ae466ac8471041332e6729385174932d60728cca854b1f6c26c412780a649fa07fcce5181a03fc02b8127069e31b41239275197a13b427784f10a6614bc0088013002a012402983590d2a0a5c7b18b35277e06a40d0847719ba084c0b98cd5269212fc37d8cb504c6194c81282a504a22aac6548225058e13642dc93118eca207a7b1cce527864c4423782a519aa4d2455580851ec212b466c8cc50842168c7b153c399ca3f9c988ccdd0df60a94555808524ca3312093cba5270a049a07fc0ff26224efc66e8ce50df60d3c65e869518da0a94555822509b2208442386b90b463312932c225018a499426c53bf88fa3f9a988c0ff19ca303459a9311277d01b6035806d04314c461a78cbd18da0a94555808526214f06389875ea6230ed478c81f126223b9a152c2cf054a1be467053bf99ca3f9c66e86fb069e32f463682a5155643ac0f893111f310a9634a82c9059e32a467082850b3a0a9435c879310f14d66291856e9fcf13742068417095a3f9a07fcce5174a4d6407f847d024f337437d93791042209496c85b7109e049a9dec203020d049e10f812715564eee63680c118b7316c0ec412785920b3c6548ce110f631b207fd35919ca2e94606938519ba087c093807d0122025455580ff027206940b98cb518da03049d28ce1059632a412e825121394e9693293b6a717082c41640ff843e31b406081dd0eaa4b642db882101fe4edc0718ce1059632a2093cc0d035246dc0d3812702e2057c02a912525fa3c5a9c2c40d082e10646658cc519c22aac07285bf0186166c37c821d270704142f5873d8e7a21529acd359076a2cd45d2815b028e40629b9c04501a24dae00d8096a6b3339459a8ba5181a056c0a38efb201e09b4042827920122aac80e82cf26ee338463685230b3a407a9a0c40d19964c9e0728106a637012493a5311818a3312986c6fb09b14c1e42785ea9fcf332c6628ce10b7e3f9a982c7bf10554bd609b862105d54bce008801d02bd4bb635b85170d714b2e28e92caa5bb08749c152b9809a4bd294dc36d26d51e2e116878aa52312fc94d528d86c24bb2892c2332749221611991249107192c9c5488184664d6243fc21f25b921f61b693068f070cb43c144d58dfe135243dc6f9262103fe10e80fe90e313049c2486f87d24c9a434c23326e521861ae934090b308cc98d485785424c32428c36125e520a62be9304903b1304948481986c64a32384c2290e111f461b692b88f8708d43e842b186ba0ac2144c22d05110a1e116828687a70d941e9438386c60e0a1c4c36307110c4e1ad831284b308ac12c42558456095212bc22b04ad0ace1ae82b2879f0d941e7430f86b60c3a19dc359067509061148240848708a412142e3845e0b8a170c22f05c10b7611782dc86ef0d841bb438586c60e121c3c363070d0e2e1b1838a88670d9c219448d898212321fcc4c507f11d463e187508f7f1f0c3df47b78f861eda3d6c7c30f591e7e3e1879e8f271f0c3c947818f861e023a5c7c30e951cf63e1873c841720a41054805905220123abc8290ead1fae41487ea8fe720a43f947c19052206239dc8290e751d264148748801f1f0400747718f821dc2398c7c10e611ca63e087288e272074389472f903a1cba3fec81d0ff9213e428884e8fe321443f8479b90a21e6a3c8c8510f21200e43088028f5321843d4480d90c22032423c87110dd204e4388812900321c440047e790e21f9a3ddc8710f751e9e43887a68f1f21c43c7476590fa1d9238bc87d0e2d204643e8810901321f440447ed90fa1fb23dcc87d0f711ebe43e87ae9067211c42b41b790b206da3efc8590fbd1cb642c872c8ec321a43b0470390d21c0a3fbc8690fed1ba644086e890632214374482f90fe1ba2416c8830dd11d9643d86e889d720c42754763905e13aa3b0c82d09d51d7e41984ea84171d8c105475b8ec2082a3a8c76504151d363af820a8e2f1d6c10541b78e9a) (ReplayFast.packedGroup 6 0x553636785b4aa97166c9c155498542495a95bd2b70b51551e04393430ac1551629a8784aa8714f42b055418c2a4d22a9fd517048154f60f680d2aa771f5c3af553984f200dc3e687c70e524a1c044832f267554de9608376aa6b13dc2da550d85265434148474d8f621d32a99c52b0c7213fc2d6553182d64894a97d283032154b62ef8560aa5714ac3648638aa53123c21a551d80865474120552780c60222a92c66d01fd548e01f818904e65332a90c4ff0c75547e008801d02b954763b4928729d5546e03181890111546604d80ccaa2f1dbc3e58376a82300dc3b787cb10a20fac1f2853d00c61d9c3b78769253e1c9c94388190112021c2b0822101ca1784a085515a82a1582a89c5750ec1544615287b4a82f1b3431c47098a2a505c384550f89ce495a383d2850e0d543627b801b04c9542e1fe9012aa1314f41c14839891e20e2a83c0a50afa0f42a82c5fb0b65540e26d84baaa030fac1bb54ff8a624d8aa7ec7b50e920642a7dc5830b591e7e3cf8830a9f313bc009824ca9ef185c17354f58136033a396c72d0ed553ce365863ca9e318543648640a9df02ac14854ed8a7a018c1c454eb8a7a4ceaa74c12d02b9539e27880150499539630a935ca9c70124a70c5330499537e037825ca9bb17042f554db86b21a543b254d9a7f2495aa6bc421077e4852a0ec61f2839535634a86b8a9a7039ca0f54d183fe041aa33c6930df6087ca335479844a0394a3c84d8a99f00d4139851f05fa533604484e70481532e11194c983221d1441184d8a98f072435584a4a98b1beca3354c3835e1a5419e54c1844a50caa5fc65302da0c4aa5ec285281152ee0b5864b089d52e63dd882ea96f2c242ce8b04a96b335435e54b38f6e20aaa55c5bf0bd51dce05582350ee54c06a559301193152c610f81b127c552be36f85e49fb30cbc7ec54ad865e05a43268312a9574c0469885a31a1952a62af91cca7af157c9eb54a78b3a1af2a52c17f08d9528e3499384a943088c0ca52258c9619ca7ecc16927f921be7ec886f23be0fac9124135826a04c410c521fa43e3fe41f391f2a93f167c2cd8ca2a4a349448f753fd8dfe201e11193fc8fff11243ff880710221d2c24581fd031d52760de8218a9371c042ce947ea8c305b4a30549980aa0572a25d44b06ed525e30b863ea92b06c498e53078b361be410f930d260e4e12424c7651091316e10e873b0eae316aa48c0c32921524e0729491843a523e986948d8e720412a18c701044a50c23adc75b0209522e11293eba7d6041aa44c04501a14a5625f816b2529521e0308258a90b163414b5483828a086c0eb5481843e4c32a3fc6930d7151f63a487b4a8a7514c0eb52ad8dd64ab418f547b82ee0c6aa3cc3f928ef1fc441254758636197c175547385aa1c8a43cc22328cd1eb63d68878a8e33354995546f82560b92a36c17f08d551ae9958cd5276d51a60ba846aa8cf1364a32ccd50d6d4e1637d9384a8c70dbc1b684a2a8c3194c188545f803a055aa2ec631029e42329a0d34103a5516e37c821d0b3a03049c154598ea21fd2a2bc107278e075aa2acba503b1514e3ab87bc98db06bc34a8c6d03b151462ce8b34a60f209436f9306a89f033439887cca89b1c4c3c441ad827e06b2a25c56328934a1c3e3544780da025aa22ccd509b1510e0b981a4a88313bc27f863ea87f14cc123543da4ea091c00984ef05295046a0883f8a877149431f41d5828e0752a1cc739281d50de4098820a86b08840428106a867039408254318b7e03949c1470f8b36504a0b3c809103e13620b2c16702ca0b7c3d1870ea85f170442087950bd506e60dc81bb005950b62cf85eaa85718549a6475b8b6e1d6a3f7c8130fdd50a60b59426909321242f55427832a4fee9fd8106a84b13649d48196a83314c431f53198b82038c40f882525be16dc42793192832041238ec1b50d321c72422c7311089508e32e86f4a8430efca0fc5c907f1507630d86f4a83717241585419853e17aaa0bc563282b4a1c3b4541381c617049c15411a7a20412a07c0e30209503637782c6a817209442785b7103e4b7c07185c110d621841388106a81306bc34a833ea80f161414947fb89961feaa02c15502a600b2a01c285067d500623992d4a7ff4f542f553fd89b24ea40ca53fb8e8a1cda9fcc7710f994fae39c84d8a77f4b7c39952ed842606827d9c699077e1232672c0e707f5337635584a89997051c0c841ad835a075a328c21f01824edc665882503fe16dc08244518ca605b422845c78d2a06bc1ac86fb043e12fc40f88210f724b64423833f067a075c0ec86b90d6e4bb404d85750c0a047c06185a9107e4a643d08761050e0b7c32885c70ec933162df93ea997b01340694ca990221d3a3aed2d90eb931b635c8ba58eb221e2555cfb30542455207fcce506aa331467293bf19ba03fc5d2821f06a20b3c1658c6d197a2aac65480c727ef06bc07193f583b24fce9e38104a7e306d424653db82e60c829ddc06f04c133969df8cdd19ca4f6c555822527762e941a78c6d197a1a5466293ef8df6168c9c253bba77e337411286fb09b2208441292d90b6e4eea9f3c54b04c14f6e16780fea77f105c07f53a38a5e091a937c1bf094d3f9e2df83f899c31a4c2464ccb843e4fba59ac6f9166a4eda65ac69510f61704142884925be1ee49ed82b0981b)))) (q (q (ReplayFast.packedGroup 6 0x6d419e85c90bc652e2712c0ab2599387600a804505d63504272829d06823692708c115083936fe26584c90c0618146df95b51b5137660f696208f4f04acb0b472b844a4e922d3c19f26a9033e116850f2a25032e9da80c9048a35ba064c0cb2b5e032c6e587a70192169caf08da50a1e57546d9803d07d6033a2d3c0c91b8d0abeadc8dbe81931e9c15780cb1b9603246fa95e11bb215d414f850f2baa378c01e83eb0b4d03266e587a7019657540648e108b4f4a3435795d6819356ec28795e1098e13242668e1d1c3258147378e6b045a026c14f857506ce5894395883f076a12cc25a8d4f0d5e073401885a72c0e032270ed5e11c3a0fac01e850f019f0ddc2ba829f01360fac01e80ce9c3b38747124e29a8924cea70ed5bb087e3872712d3b31c513846aea95bb1c22580c7394e11a7663b623d3c2af1bf2015c6e78df91cf656ec75b93b3087e3b8a216c7a7060d0abe0658dcb2c3a587c1578dcf191610b4add8eb69917132c266853f0a7a3842216c4c9099a08a428a95e11c4a322c216857107b5322eaf08e25007614543b3925704ea39623b5c02302ad10b61b392990ec24cdc3078603067238f4aef8ee2855f587c06595e12c3a38946e5876b2bf2133426583bd1a6e58346df82af1b464e4c6db809b007612f421682751b5d10b61b385750a2a08a492b87670ed24a6494f8761250e0a1c30586070ac217842f186e90f361fc415994d300ca0e1a157c3670aea026c01d85150452132c25e84c9099a09ac92b87670ed24a643b09287050e182c3038561055a0abc2f186e90fe2507c646842d191557e6af180ca8ed7587c2ba80cb2bc25874712803b1b96145426384c9099a578c1ee83db003613dc27793092bf21dacaa4827504d6588c9dc8e470b52177c20e837701f21f3439895188ed715d426384cd0ede1dac39792e92a32581c2d455f987d64ee401d85150452398cb028e6b06c658943b395f92a9158962ba92990ec255e43078603067238c4aef8e7eac47026c41f9299050e0aac1308e00ac3f032caf08da52bc2587c7109621898e132425a561fabc207bc7104e2585420a6c712561dab5e032aaedc12b02ad033e26384c9019d515e10e9456819f1f343e4873125d2033c2d581cd2bb5586e29f806104e2095a272c51509c9586628a9256ac2f07bc0af55fb808e56f2708ce9527263842065c0cb2bf6585626384c92b8d584e3268764aabf161414b4de78a7e14f46ebcdd72726379a2d2c6172abd032eafd8dbb2c2236cc01e8dcb0a260f9c1bb87c925d21f34398809d098e132426684b5096656ac0e686af1b9e032c2b996070b4958461d38dc288631c0c2188760ac1f1b3432055fbabf6371ab06c4cb099a14fc29e8da3272636da741cecb0cda393a703c4cb099a14fc29e8e0727263a0aa2cd45907f1582e28982770ac55826072948aac0b132c266853f0a7a3a2e70193931cc5382e26584cd1c164e4c7455375822e4dd274cc4cb099a38549c98e98abf757ecb02560781f2177c20e43999ac20e6474756059db23afcadd8eaf074e10fc7395603887e3abab00ce0d27263a3aafdcdc72be23a8cafd8e72abfb1b2c2d755fbabf60f9cadc95fd1d5d57fe95087c506ed57f626584c91902108463f55fba76637d4150829b1da6388429586cb2b2957e613a8e46abef00f406787310f9a0ddaafac5850b5d57ce9e985eaabe30e9c75f55ef856a0992af6c12b05d555b6290956c9d9f132426692e29b973b3c6e595eb898e1324761c6cd096539de0348543070d372e6e58ec31ced57a626584c9086e4d4400e84f92611579e9bd8676aaff05ac11186fb29914a2e19b928a9dbf185c095957e9d6713bc14b4dcb9dbe111421f8eb31b95579626384c903e212d2761c3a71d8554d62769534abc7132c26484cd07ba0f6c01184ff0879578626484cd016e163c1f155df8256577630b82eaabb71abc25b55d980360342759d5bb1d65575e26384c90965575626484cd07ba0f6c00984ef24f91b5e36b84d8aba714cc3c255d189961324ada55cf82560572ae6c6170c81506e073941aab97131c26481ef2b931b3425b55c783de12d2ae2c21f27d1570e38093b72b834f4c2f655bf8d3252e4a3955bd822e025aaddc4cb099256daadcc61526a156de0968436ab6b0dbc97c4d8783de12da6bacd87272635d2ad9c52f049556c6ad58d92ab5f132426695ad8b060f6aad5c4c709921b3c25955a98df61af2ad3c4b109b9569625f862909aa568e9bd8672ab4351242b0559f826a4d22acec339052d566e03482569e6b0a6c79a55998d9e5652acbc69f094156562c285b4ab2716142d855918b060f7aac7c4f704c156362c783e0ab17060c2415589856a0982ac3c09d07d20332ac2c4b3037e12eaac1c4b3097656060df84a8aaff0d04175557d86a60baaab8c09d0ae655c2abdc53d00c60e1aabcc575053e4cdaabbc53f290d55d629e8562aae7136c926557187d20f3aa52c665294955be00d83deaadb010c121527b813a15cc1f4927b079d55ae30a9569891e4d72ab3c02301a9559628f860504820b7c3d08766aac7045406b556190be1d4aaafc6c92abb14ac320555b87ca15cc2d555598a56160c2da54f18a5653c2aabc04d2aad54862779520aaaf07ac93447198e321f32aaac5750b51554e00d80d4aaa30054aa7c02301a5) (ReplayFast.packedGroup 6 0xdec2898557006e042c06482550c0e35cc6cd94110482495c177829d1af63b7c6bb41418aae050469e44eb8aae13aa667d43f137209d40068557028235ca4dcc00d0aae05046bf48058a56182e2c295fc89d7042c065400d86f6003408584ea8b4f0bec12044eb8a26131c26585570196095430395bb1d6e37b472680431b4609d4120951d282219a46ac823f833e120a006c37b0aae0034ae9810b04aa181c6fc8e5904ea13ac177823f1c7913ae28984c70996155c12a86071bf2010c120951d0ede19a439384830306067ca938d66874701141d144478dfe52c21d1c06f1add0036006844704ea09e4ae983a2888f574c6ef8277076a352a006d5d300190f2615a829087470ed46a2400d86f6155c0858255009a0f2400684472b96394c17783a31c71111eae58df4879300dc0218d451bea067c0f6815a801b144c1b1812909920f24223929f09d61d840068389084226e2275c4cb0992108c2138cce888f131c26487670482354c6fa43c98a2615c42b9860b1bd2547412086692822169c6aa41418216032209ec4411c99042e1e4844702160dec275813d1ce60504737413dab7200fc28a8441027a3ab2275c3c92b7213ac22083b51d5913ae08583b51cdd0f26223803f0a2a08a4085837b06c604a426584c9099a20147018e7f0602110c735836f25f210dc9a88e310232008c00e84f90c0213fc1f18e670792353c9a9830904c20b7c3d184eb056a15f470c4805888e1454114810b02720dec1b181290996132426684451d763b6470a836f25f210dc9a88e430232008c00e84f90c0213fc17a83e31d52201416f830904c50f2628a822906c6018c7258767253e1c0c3b083c92af520163d184eb0ae656ac77144478216111c4028e011bc638162228dfc9c0304e426584c91c0a11147008eba9c0b132c2648e6b1c0310dca739350900b111c085837b2b7239ac6f6851300823ab4a71813d9c9a04e46ac935f0279111e085837b0882110c6f18e7f1ce639bca7181418282143cad58e7a8283353c019813926be391c09ed35504f20624334934682170dec09e853509e24d442988e012bca0eac085413d87560dec02b95f126c6042e08583a71ab9042e09c8ee52baa0dc408583a71be1042e0318363025208a428a8277027a549c9a387210e52042c334929f107a1da4abd83890ac2392c32586fd06020bec0a086730e062194402844708461d841e493211d5104f613b8515045204a40c1814b027a09043b387690e064a1c2b1866926aa3a7c04e8d8e9c033b646ebc4431d5d35d6abd87d70edd322e019951a872b131c26586f126be38721bdc55706f60e540658e351c0e322a1cac4cb099a375a1bdc37b0729322e26584cd1d150e8e0f59272872b155c0648d7504aa131c26584c9099a0e549c98d531d1d0e562ab8255019235d426384c91aa638321bdce09191600d413b84cb099a382c1bd84df0886110474c83a327260e521d1d5eb1d1d0dee70084cb09920dbc97c95b9086e4d441d18e99002a007427c82f72aca111498483091cc63814958826506f635d415582b51d2a215c70d4e018242047c70084df0c420e8a1cac3951c0538261da8e0a9c03132c2648119024210f426f4dff83d632f2089c4c7099a044ca96841c9b771e84117876105c215c4ace43a3899613341d141298a7a14fc094821509961bc426685571c02382474c8e87019609546dd82ef1c664e4c190925b1bfd3a1e29e853f1c0214f429f8e091d32382c1d396052b72110426f4e33825214f429f85570192032c12a8d751b760bbc11f8e329c1304a42ab82fd05fe3822725c277048138d61d38e0a9c0f11142208e071d3138260658dba9c0f56e426f41298a7a14fc0948e0a9aa707b425a43a39c664e4c6ff41298a7e14f41d195d10252381c26fc4cb099a38249c98e86825314fc29e83a30aae04a21d1c4df2c1a0e8c6a986f10aae4d54342853d2b723a1c703c4411c69354e29f853909961324266939326120e5400e9605088210dc70443a3842a1bc418f853d0a7e14e49af83a326a63812645c4cb099a354c9c98d4689bf14fc29e8e010aae04e40658dbb04ea03246ba86071916137c02180352c0a0e541d78d5289bf137c120876f0f96381c71ac3a72c09381e26f84c9099a0ddc1f292e31c0d387634284828253095409580c9025235d2700c4cb099a392c9c98e009aeb132c2668d749bcf49b43904dcf825636fe026815c9b77132c2668de69b6717f41684da581560a526d1d5bb1c9a0bbc11f8e349adf044404b4d378e521f62303c0c9055e56c21e7c061299909560648d6f04aa373c157c4c7099a17f47084255819235bc30380cb1b4208a41e782551baa36fc6e5960d0a2a0d943af87cb2c2236cc02183e506ed09561e78dcb0196368428a82292c1a03246b782af09da13bc2988db306c2010c3058dbb07ca0ddc3e287cd253249b43b087711a6e36943e18da304d609040558297052a0aac1a08da905ae095269bc51504520a74414925709ca0aac1358d412776368a305c4c9099a02b41f143cf8ae615d46dd95e11b490abe15780cb1b4203246b78dcb079e4d8c6d943cf879e181e7678dba879f010c1b385150452583469b84bd07ca0ddc3e287cd0f924a6495087610ee24ba4300860b0c0e183c6d48e1d1c4a3694052829d264a20a41e783d10b52)) (q (ReplayFast.packedGroup 6 0x5952b53c31f063a05ec130560d8df60514b06551b8dfa18ac2cd951b0ce15a962388e58ad4714042ee531d835e4c72b50c2232993052ca64569f8afe16bab4ec233046e0c72b4dc5891b495a669bd8674ac1b086c26c882310421d1496c960d03214cf699e84d8ad2f1a54b4ac86d0d6d5a4e409882ead2315142b75453a98606bca294df98afe16c22ebc5d71bf15a3e37b86290ce54ea60a384d32752063ab46c019004e0362b45c62d029e030c7c55689a38646941f58fcaad0f052c316965492ff0dbc1b5846491af235c46c850a92fb25f44bf850a92ef25d44bb850a83cf079c06c568585f242ea9d5c223028e4eac9bc5683ac7e2c340a78ade8cf305f423546758cf21b5433a56818df61342b3fc1bf03e559f634a967b8c521adab3cc0f70431568e37f862d2b4559de318814f08914cf6411882110be211c33986dd267959d610f9674999f333c269567589a6208406392d91aa558ce235963308c959ce0578294ace34d24254566f9a2e18b4663566d84461114b244edf9d9e1fbc76f566b895208342365669844605a4b244ba58d6e2e940eb56678c6203fa19dc69506755116a2294d4acc318acb3056658c621af2b31c6fb100d568ead184d0acc31bdcb2fc2232b51597637b86290d79596e0a38196acb312bc9375657ac4a19cab2ad52f0ce5594e26095beaca3168c0cb8ba50d79593e9e38196ac0f0514b03564d9046200c224564b8046007407b5649a756134ab23c17f0645591610d86f72b535114ad4564382da113ab20c14702962e8ab1ac6ef2c6958fe0a3814b170556fe1ad95beac7b088c1108a80ac771bfc6294ccfa5b6333a69bc06329da34dc04356398e02201ab1bc35105d558d623d8682a8931bf4a24563382f210eab18c169100d58be0639628ac5b0efc1f7562b82d20c42b14c21f27c9589e25384a103864d22a56c6ff29594d060a29340ac4b211c42e54ad844652b2b11c1690321588638084d0a683086c9a08190aa231ec418954adaa2252b2a89c53d0e114a0e03195132a85468694181949f9346847e88fc507ca3f22358c6b10ec935be27a84f31add0e2e2a1838a89d300d4272806309d1587e0ca92830ce558760bf8320abaf010c120472d80861cb2acdc5432b355366914900307ce47f2a2ac1332bad1cb6a6c8e9483bb00eca8c872d24ad076e0d8945528fd065e0ed81f503b9064e0cb81f7032558460a79388ac1b07f40eb4cd5a902335492f5607a9024b6c0ee44d78df6135ab02c00106ed580e03b8262ab1302a4ac450e3a1b23e7c1f390e2abfb07241a650e1a1c243d203dc07b04c14bde97b808cabf316742cf8c3699e3547426e474980c252220dbc53f2c36020c2b0414982d605a4678411d8c52493203fc62b0dee039426282210ce6219442d87490fe6082ca6d8765032206541fc811d01461a4c0a2814900fe06dc38555d9839206fc1ab55d786860baaad8c2230c9a05a437f95b09fd7167c06383bf1fd556c626c88230e8a1ec442f831103220be433955ab8b3e031c7c44e0ba0ca382c84855a5829618b418355a18dfe088c26c559f80225762acec33517b5425e17c9096ab1307940685577828a2db2ab2c3e510a152e602694b8aab71de43eb87049e2700cc789554f868e0a5aaa4cc6f0b36318aa96c14b0321548e8028f8705f23efaa8ec1f101ad546ea128862aa274d0c04354cd8cda491a988c699262152e60f5954f02ad52d60a08c66a96304d421e54a7abce1362870d0d507ca4382a44c037010e51b697b8850a8974dec26c54498bca19dc42f884ca84b213c2f250cf8f963a2a7cbcf97219e0fa47c94f9787d60f947cb542181560352a0fc6310c5a328a915d20124560f9c8034de7806e0184b0d8de7010d50465f58c330b4631529f9c3ff25754e96ad083768e333a2c38c961aa6cf006c14a53518a26512a99bd5b92b3d4c961119424a52b088c94a478b853e1e2a946c51925194c2601e9500a5f31bdcad252b185f6548a92fc6f9294d21e637d88789c2b151470a4de9844a37a2725c5151c9544860889488a11300ecaa445a7807e169a7d9c52b2bf93b8e28c955a9dbf039ca104ecf836a3eca26ac4bf09a921061ae88409d2b148474a4e87853e3a1a272c03509c93ade1389576905308b44144ea98272032a74fc4c924bd3a5602183769d17144c4284e87813615d41434e7b80a6585a733c00702bd3966332946c9c7b15142a386f49c6b152cac443118c9a0c421fdc4d928ee0fea719d4b5290138760df84a49c370bec17f8f1e9c3308340f94e158afe148c285407580ea0862705c445211138269a7826302e24482703d41d05d5380e119836b0aaa4af2700c42120f50c0e16a83029bf3174c2854de981c652349db4da38b3a1be42f54d9b81ca16fc1fd4d83816a125c1f04d7b81560a5a6bbc5bf2b8535be93081a09aa706c46674d45843e075a667c21f03b126e607293f327c9181e37f922482cf181416f41418dfe088c0b394ba801b0034af58ebe8217046421e400d8aae00341d381411cf6042c303463b8c2e18ea0a0c00d287e0e9c6f1837b02160502275c2fb17b5050628a82292b7239ac2ab80c904aa360c76783b51cce353c01a81150282139414e8e1903d64d9a0a0c0630ae60d8c0948767253e1d842118388801b26e40068ccf09d635141da81409a8b) (q (ReplayFast.packedGroup 6 0x5074173579589e2199abc9d667148e18b44e156678c52599a30cc61d0c321bd2873c43f21cd5e462a582628e3f1c7c19f54098dee1a54a04871f0d6d5e3e30986110de95e3610e80c103b15e2e2998640af131bec318869528cb519426853cf81ce4f3a727ce4f04315e1e2e4825110c15e1632b86550a155e0e8dc91c5087e4692bc0c1730cb644640d295df0d0d5dfe3258676aefb15b434452bd8ace5df21c7c69f0d361bac23a86830c6e58cc1c792bc87af0f5c205577d8ad64af2bbdc65928d20e7ca0057798dc617b2bbbc6350d055dd611d82a8811b0944189408b8cb211aa000c08d0002022abb9c5510de91a7627784ff0d395b863169772837705540a980f1043206eca02469d8d3a5b82705d0e923d6382abb9c0ff0c62315abb8c233058d5dbe99f82c6a81b503419147958b8217ac3ca82b2aeb31724a69975905655db621092368f3f13141ae85c90f3e0acab12d6250d695dae0b981a0a52700fc120929302a15da63e58e94aecf185421a50e9a1d247fabb2c4ed09ee16babb1c62926e15d8610e80c103b55d7e2c583daaebb16042d745658ad2159495e575ba836534cbacc7f30f395d5e0068dcaab8b1c04ae2573783fe0fe2b98c121023e45ca984c51926115c962909736ae1307b4b9856598b265c92b15c32f2c5533962e48ce49c9700d472550898a364222b0ec69f2cb11556332961c80f7155403d53f38b0e4fca218c367086151662629458a85f0d74a17416582d2059299ad7092669486e8e090c504d6443a854d0a904ea09bc84e50a9a1da099c89450a78542429a84fd1ef1fea0f9c90d4faf84de09d484f445fa222471c13590c6887b117c21e4f939f260a8414f90a89f273ebc14e8f92aeab288c2108a2ea2bb43e48ae9002aea70e3472c553f80de5cca91cc521008654fa7eac4431fa943a691c84412121405e80b90e92041405e21f8445202d5d2605680d895572aacba45751802e49f29cad6272b22008c9a49394ae9f1bf4a9854498abe5122ba6c3bf084241c2610c1b1035e3082af9c7012be65882ba5c54f04bd51f60b4819128fa51828a4c4110bb945062b9857522813c86799826f1e413ba677b826f1dd13cae8a48f7104de3caa8a4c27904da44ca78ed74b2196452478e574bae9645241338f2aae973d341349114a29309cc13690a2a15b432c7e8829b22913c3610f81472c913bae7868eea95572aac856829f1f313c3614f82a11e195d268aa8ff9053643baba3c2232c915b5eb6b8df8ae8b087c1118adcae874e54ac857419f3a09a47d4573f80d24f02b9ecf9d04e23e32b9dd0e72036110c87b50fb8a3a43eab9cd0b3088a402a828d04b20b610fc82851a3aada3d2e9fc8e949e1742847948f1b1e1609bc7884f299e9609d41338f289e97468c7a550a1ae7209e4136827321415ce6889909904e24322889c27704d2444ab9bc5190a2643e2b9ac5150a3614848fe57338a9e09828dec54f057a09828d1c26b1e453d9613587089bcf09c46f34f599eb2111422091bc9eb346b422191a29ea701a411580a527813c067a98f011e0610fc7844f539ea611142208f649ea73d642218f52a1d311048745731809a5b8a868d0d12022110c86d4ccf843e333ab97cf47218a09a4887572da21e47041388f469dd73bac14e8ee6a2bb0a6c8ae4f359df23cd478e4aab853a2aaab95d01903124312b94d261034d4bde428803725ed5bc68f99247087e48ba310c6212de15c9e01f8f00ae4b146497f57239e5e0a7478856a388225a8ab73c21f2dcd51dea3b94d2ae4311dc96a571fa39a0a84864571d865e5952b8cc7012e314ffe380822327fd1bce379971b826a10dab8cc59f27fd5c5e142941aa0f741ec21f9062ae2b0f9cb89c5210e595c46b10970fa7a617a2b86c70127fd5c2e0a3908083ab086c0ea41dd85360772b84c36b06d20eea982d481260a5022b83d5810965512e37f944b0c0d5c1626e84ab2e05101e20380f68173083410980b924c15c0e2c383ff07b50cf618881fd06795bfe11296feae0318a4a6256ff81864f8a03fc3350c9605ac03f56fda5ea5292b7dc06904b146860b591a124495be637b84d8adef192c9c552638b365352449c8951126498a3d9c4ad24dd1e6e3cd87b2adeb11cc0d25573aae6491ab79c8470d65529e37f864b294d5bc609b843aaddf12ac368438b80d20e2ab76c6fb07f55bae3ab8196aa1f543c04456e9802e0094069566b8dda1bbcb3556e7835e333ab72d1cd1f9e0fac8d456e3825a0562187c169061d5b8631f86d0adbf166c92656dd8a9a0e42833c3e720cd5b6e2cd9384adb3185c1744625806a1892b6bc4ed2dad19e64bf8678a66b4cd42a683baadaf13bc2ee54898a325222b51c4fb2d455b562c383deada702a40538218a5af1bccb5d967325ad5b46008801301ed0d0e099834305c95b3e2c48294ad9b0b54a3056cb81660862b64c47728d14f162548823083e4f12b63c3752d8b0dcc9e056c3a48e0bf487756c195d2053c59856bf80260a52b5ec66d248121e634a8878a62312fc9889378a67b18ac37f933ca52306c494856bb8b120a4ab5cc16b0c965ade19a9686aa5f192c0b5952f0ced5ad62ce859f198d5ace9d581fd2d63051c9c456afa97e51f4a5056ad8df65a82b55c35118f55aa627c84ff0bb95a4e2628ecf0d325a4ab2ac1690c9a) (ReplayFast.packedGroup 6 0x14fc2b042dfa10a47cc220922e855f15d42d54185815a4bba089c53f061609bc2b1883724da1e8412c800b05bd028e42294f480b7016c6fa82e1019657c473980a30882044c76c4119845a026c3814113ab723aba04fc22b2e7d016e157809f00b614840898d610232177c0c2839710a21cb43e4826925d238342fd8ed32aaa16a471085710f850e5e26484cd25c63a8c2fc83e51da5061608c85df02263584290805b1b965054094951509c9046604f84c7099a3842089c5210086027c02d83b71b96505409492570ed24a1c089409f813e358408c83ab1ce5046604f8d611b26028c76c95b91d5e110406483b91d7d028e222843f2fca371a04fcd930076016c11484cb0992061404f8ed90a3e48240518ea32bc2388404d839724ae1d9c1d78e7306c21c0c21f8119086e3aba1d7c05b0076495c3b38229099213341ed95e30ae23abc1b38761075204a46e54399a89e21421cbd41505c30ecc75f40a3813e3b6428f8d931ca602741b281850076016c114925705c21d9c7398703240a028a04fc185013d0b8602d9714830b132c266806100c6580204fcd93013e061475183e7055f57c47394185ab5e3b4c1f595d51ce5027e6c981851d465784710809b013e39cc29895b91d5e0d9c1578119240a04941708dc6830b364c1b2809d013e39cc157920503090b8671c80552bbe185c0af83530c810abe01d805b04521c4c3b784e5079106166c980a38752032204fc05b0a42394c396405b84520b841cc8e7306c2010c2908dbb1ac2375c7518397013e364c1d780c9013a0f9c902885100b64f7a04fc3971bae3a8c6dd8d61073239cc290804306c20b841148d39097a02ec1578ed32aca0f943e287cd0e52016c08a8e8f011252240c182212972371c90281850e06028c04f875a9d1f36ec6b08e5384e6394a02dc05b00c25d5c71a8e0c9baf0b84af08e21053a5254aac8ed29b7736ec1cf8e8e9b770e5c17083b72eae372c1358129073239cc2908dbb1d2a1f143e3926d250e566c2b082ab0bbe045c1684dbbabc23a8c1f38d930f4b02ac97743af85c21494150829b1da6388436585f92be90e6617083a91b960eac9d885150726371c7478d6100c64ac472942e185c20e5e710829d053656a2170ced92bc23a8cbf083971b260a8404e8ed32fc61614180803f240a578475183652412147c11484cb099a0e643b382411b7638349c988691d1e0b843d2871300c635841d78ebe9b7709ac1e4c3a91b950e66af08ea306ca1e8438182e110d23834034806107310b8619c834105c238e21cbced92fc20c0490295e11d460d94904851f01565f9c6eb8e392fd21e846dd82e1072e0ce41e48e0cafd30c0401f851f0ece0904bf597e90f863832bf5c51f060200fc3b3824109ee5fa470682b52776358413b8ebf075a372abf4c26b04d2372c1d88d609baf57446eb43978252150c6e583971d1d5f9e76c97e12fc7111473957e1afc6372cbf085230b0a17ec2d857e5ab763ababf0cdc71da60a84bf057e39b8e155c06497e19b2602acbefc1eb022a32f2ad4cd93055e3b4aa57c5230bf616baa4ac29d0d963b4a902c121023e4812a0acdcb04ea394a904c6050c06481671c95d11d5d463637d95a89953482421f92048feb1fd4824843f207d1fd6222844123191f3e28a827709ca5054aba433d86520b5434a86f70c565a543d787b906791d76a5786b48db7525465488708917122c61a86fd0eb9122e3e78c37091630c43808c33059e29f41aa82250db62dca245c7cf091630da3e7c6f90ebb30cc20b8c310df630dc3ae835516e51d763ae8c330e021be437e8c31186e30d4245c47b09151d763fa8afb0f9e086c36dc6fb186e300c36d86d902c60b3c53e83510596307c5f981af263a038c3ae47f5841a05d420b8c2d18621fd437d86ff185e30dc61a856d0902300c345814f0d9a18d4840934d25011fd60b181b12fb5122e0b184dd2b4e12ac5b98c2f03621b6c36c86d3082e10642068c3314fa30ac10e80e50ea2206c3fa848b1b36107c210837d185a5f7632c8464afb71b543698421089e122c405c813101517662ec86f4a7c7087c9f14dad898a12fc5e18183028e30e4664815b066236b20e1c1c703855f6629585acafaf3ad42208e78afab13d428386388387070c01657d38aca1bd2be8c21308d95f3e10784a8af9b1a7c2544cdd83923372351c6a30d4e142a3b5c0130ed55f2e2cd8e78af930ad403d4003898a130400155ff807a57fcbdc57c78be61bd2be2c4c5098202942be83d2af8713dc2d857c185560b42bd9c04d2f650f361808e4a80071f4c94f87df0f8a0f340018376af73131426097b8af7f4a7c1c257bd898a13042b983caaa1313142619508af7709d42d357b9813a0f32bdbd29f29d95ed60318384af6707acba440a1a532028414481b30e05023e04781a687a315cc1e857b18062021aa9cc7672a715ebe3ec929f0ee254e641b84e50b3e550aa43c53f00c21f14a9c926d290d5eb62df95c4af5711e4045575981ce5d622ebc6350c6e175abd4c65b0de95e9e11d859d21954a2e11080852515563605b958caf4b19643425567802a559abd1c017004a035292ad25504c95e6ebcd830105ee40ea080c20302015e8606180c517055e7e7cd82f71f795e76330846aa90b0d24a42579ba0220be485b579997de2fb43158bdaaf2f))))) (q (q (q (ReplayFast.packedGroup 6 0x2404a528910a9270304a49528b8dfa157c94557d3a1ee42f417990c6af3f5e7c80057af86da0dbcacb57a18b7e5c32bcdd79b09e6140416585b0af370da41b6886f127a24349c88969018226cc11d8f9a888f26cc47f89bf137603fcbd084468b8f520426b85c6aee30efc4dd481d81ca16fca2d47ef9fce1fbc40e576582ea119a3f4c4750fcb19644bf46d78fca1fa43f688250dae0fe2bb0c8250b6e5302b9fc4ad2d955cd61b5836f2e6305d423b8466ae4b166c2f5571b8bb60dac1b680f508155c561b4836f2e1f48b48f7843f24815bf61429694ad9706fca315695a9824efca0d52af81ea4aba8ded5dd25ea04cc940417b8cb60c7c18e821502f646f437a47238cb60c749cc96a683af06bc10f86ff26f2208c40f882110be1ee496c872303ae0bc417c9224acf31a4c9ec86f70c522044b4a461d8c3a10d2b2ac6292ca959be2cd970ca1c73e5c871564797ae0cdc5775641a1b646b417d9068ac031bd424c917c869757641a5931eabe31b14a9a55e1835e031c9f155d5843e4e12ad7cc37180651745b94367af360d9a2bfc57f0b021bd21fdc0e70b920feaad4d6d32cf1563e318918caad3421c80c82f720815566b208aeb029e2ccaa9cd173160904de09b92a6aa2f434c87284412031533630a843aa55302bc0588590a32f1bbc34450d9ae6a5c9486c850f21ad463e31a86370a15461e876866d21e145dea669242a2e7314c19a8c0a837706ec0d251718d9a5e2a8b7d085088a491a7f7cfef087e3fea89ac5510cb20e42883c09d01993f76020837681d303ac07483de9e73144c29f93a49c5b05fc1c84e298d9253ea6e3c6c92fb111a60ba865908f211a23c5c54b0e051e1e2718e948e9b01c42b791c08e27089426a470b8d66179e98985e68e0705ccb0141138c0a0bcc089443d8cca591a217ce291d150d9e6e390da8247123c31040fda3a23f747e940bf87d602fc07e8f39076a45d207ed2a907d602fc718917707d245c403e80fd22e6123c89b813502460eec1fe83dd07b602d427f843d0431048e09a848f2e36545c22c84ff231d03f601883eb017e4aa48bc83e922e2107c1b3955922f6048c8b7806301fa441c8cb90b7276640ecb9882ad226a08b404d870b001e1e1c3ec9186855b0ad48bf40fd817e0fac9549179024645bc1f4917101fa44d480983f322fe0aac8c840fd87d602fc954917904e208acaac917b024645bc018850f1c5a38bc04d80fd055a1c84a9c9527216e4ecc81d818922c10ab60318367253e1c0c21794ec824702fc1f5956881fb0184138853f0aea026c11683670062143c067878b0ec61d7c3908837055a1dd438980870112158c75b812301fa1d32aacc3eb017e55648b79569873645d2aacc60307d602fc954917907d245c4a4f913520260fcc8bf82ab056a4644883549f80c614f41b380310a1e08b404d85750ec61d7c9428713084a53b2954c3eb017e0ecc8ba5187a30e55ea8cbc50f04ee5ebca9c957b2532461a8c8d57b2552586a8c7cd830431461e1f483eb017e45c41f9975920263a1c89a51858b1612541f045698ad25e128bfc0b70b1e0a528bec619087544de058840107b93cee24a975e8a4f125c0f184b4817f0fa41d39185074e02fc82083a7231e4ec41d383a92772143427784f10a6a55a48c883a707560ea4293836307d214f48c5919521763cec8be860304ee02dca9c80cf226d149e1c983a722fd02fe05f801524fa149c2778023293e015c1f4917d874e563c8c850b98a62190205fd5a9293e0fa485c83a7293e015c01c90bb231608a41508367024255641c984e522fe018c2748767017e1c0a85cc057269245f422a90b9232e545c1d69186a32f0eb48cb517da30a545c8c750b98a1e4d2422690b92a2e575485e50b98a1e42e4ad7917cabab4604ad7c2772f5e53b2ad4d49f00ae13fc278927d00260fa4aac958f8a1e0e4c1d3917f2176461413b83df2f5e0fccabd555987520e9c8c8549f8756527aaa5c6152a2f123c21d549f874e3cea3a6c1690e9a58aaa4ad6fd259d52262fa97d2a89f13bc27f864089d309dc2745303aa2e4c0aa11c4cb28455056a0e82ec902f1be4aa5471b8e361cd23f8c3bf0d3206d4767848d102e07e43f883f8a7bf0aec13053a188c60e429b3c00702ba057c0cd93a082130ad4ac787c28207040c0fc8108a6330d6c0b487509003136422588011041123626c943709194b4e1cd840aa4c70394969522f8b3a5d82904c26d04e219da902d76526b1475e37c92629ce70a4414980231ce5453e27684f90c8143ee12f825d09ee4d9a828d70f276d3f7614f914a9f2717f42d94f598e020a9276cc291015e5b2a769d3bf020d3afe32d86889d5f1704ae14ea38e024c649db4e8f9eb24142739c4f709fe0bacb534e538c52303a71cce3901fe0cdc6014e3986620cd461a48e7acce59ba472c8e711ca00b213fc55f04fd388621094ba9c230da42b883969c1b160c1f04df58a0613d42da4dd789e6141449e8a05140228242af86290c72492a6e3c2392f3645ec17a90689b771464289851d249d364e28990fa9ac346948dc844120a534e6a4f8c9f0b4634d2654c4f709de15ba422cca923ad1cb627d84f30add16ae28184f50b5915c628084f30b59133611a9770897b396403d85548793196c9ed43af9f26453c86c829b1fb90e5e26d886e85c3) (ReplayFast.packedGroup 6 0x16fc2e0980394265c6c4cf573d81ca038cb9e45ad882616b2c00c59b2de13f8e7f183eb0bfa485abffc1b1270d5ff632d8686aff743348a5829b1fa55fde06891e726fd5f9610886f49fdf5f947f791bea1cb434c872843f21e13fbebfb97fa9faf3fbc7eb57fbafca0da41b79782aff30a847e557f78a0a13ccb0757e5a7225fdc17797e4afef24cc9c897f92fee42a2bfcc0d123cd575e29095d6afef0edc45057f58cb60c72bf9c4c3098210cabf8c00f0fc60f4abf7c8a1004e4bbcbf757e98a0a13ccbf457ef92d213cc280836906da487caa6909eae8f0da41b6974723e95e9e2b8921fa43e4776bd391dd07d23f5abf6c14f0d9a4202bf5c15d286d5fa63209436afcf459417b91c4afcb0dbc1b490eb2c2e545aa9ec027003254f2bd3c3e52f4d5f8e08b88a0af9b00d428d92b724ad5e9e1f58fe4af3754dc743561780560064b0b55658a325592bb8c52124ad5d1e7fd83e724415d062e085bf2e7b263cb8d89f0adf717042df8a172e36269ab63c36906da0dbc8ee843f242558a628c829f0b524bac428546da8da02227cbc6eb0d0d382e25d886e91430dac1b483bb0aae17fcb1488a092af05cc9cb48cb81a2264a450c0d109e614044bd850509f6255c2e088a1083225dc3808e0a9143255c4b484f30a0216c44bd8505004e0da427d801906da0354450886f243e3abc7cb89771306103425888cb11f158a61b58369077617fc27980270a02006493f85b101a20a549668aaaab8b0344168548d8a865beaa1bc36906de409e81391f5210e11049184feb93ae52945134fe786da0dbcbe64c6d844a041240bc225291a13621c0c175102d0c3610f86fb27b250dc26c40d1859203420edc4ab2f5d0346b8d830d0702076c16580d11fd626d44e08fe710a627044da85bf12b6368c63689c29fcf03943ed87f3276e3f9c4df84ad2ee226ca7f5d6292b8a0e0428284f3004e0064258864101aa3fac2b8836906da5b1c5228a010c62168c91556c7ad8e3e5c2cf8a08ad8f2264062893cac531414279802706d200641b6824d2b8a12c4320857101aa3fac11d90e3140228242ce863121f93fae2b8836906da0dbc4c1897b12d23e5c70896f081a30b2c2798027003223fc12688f901a223d411d84f30a020da41b6890d0b62438a7cbc59d0b3625a24dcc6fd137131b6258841c937303942df855f2795233e112970c903b14140158355119e2404b1b911883b70c347f581da902f0dac1b7847308cd076e1c081db102e030c4b44817ae3625b40728983043a0b2c4bd85bf102e25a20edc2cb09e614042d7838101820734013801901a20874b8d836d06de4e440ed8a1501ca041439a92d92f1a4f940d889e719ba28ba0edc38101820874b8d8f9703b6207450d89b913d92076060821d0df21674636881d13bd3e5e4a0881d12a5076e1b7836d19ba0e04060821d1f2e270c4dd86f90b3a076a7cbc36906da08ec7cf8f970b3a2822917c6f9245d3fae7f5830cabcf5cf413b97409fd70b2c7f595c5ae3610726a9d3c71aa556fe1b5836f02d205aca4dc9d3294a28829fac9f526324c5ea5289c89fd707341c0971b004e006416580d3119712ac279850106d20db42d888cb12da25cc4b483bf01863faa465c4ab06d20db406088cb145e285450083bf1fd70e5c7f248cb818212ac10e88990b3e27e44f881b101ca4fd244cc4db1ff10e06b8d84f3004e140400c836d116e0e0446082cb118a228498b889901a2232c25588b30b623fac45e48cb914223142798501119616bc2ce88b306da38440638ff8a62f16fc25884ad1166232c98b88bc87030e0416588c487030e0444c821f0e02136441092d9108e2284adf88af06de0db466e88bd29360d4446555bfac52031c45953e98b3a53526ebc8ab294a22e244ec55f2b89224e37f84d087030b2c1c088ab113a22a419284f300320934b8d88b706da23142df870111260d4cb0e88b3115e1fc445e4893919623142798501114216bcbd343818a0a00ac27980270a02006444e8381118e196c454824d05960d541a788c5114216bc46582eb2f4e0c7c83c833111250e06454836b06de529445c864b0dfe227419982cb118a157caf384d0861b0c34165971b116e23142df8381110e23046eb8481112a088c45097191165375e6eb88ab07025c6c45b88c5110e230438085bf1d7e155cadf889504464fa2adfcebf076e46da6ebc381113a375c8df832511513d667ac88529baf221c4608481112a05a41959747029622a2443c47b09b90e0639688c7118a0e042af889c87032314b8d88b7110e56fc46084dd08de22e44598dd706fe0e041af836906da0dbc911923323ee0f041e18423084a5b1aadfc8c70dfa482e2df8e0bab8213426ebc36b24150c36186979a929f253c51e87011485253e37e86ff14710c36b65971b0a0a00ac279850106d20dbc9c882cb06aa0d3c356864105d6253c0bd85091bae4d2c747902504ce25044a6893312a6251449a8939098a16fc37c830d2b7d375e27985010b5e00ac1b4801906da07ac0ae886f106a28044fe8a0928a225a24a7c50506aa13cc3208501069e16bc9c896cb06d20dac1b7872d2f26375c0f5934b1d1e382cbf18275294a24cc4a9894f126a0cf449c57e386d20dbc9a58e8f1c1609d44a2976d1285375e1b4836d10de1cb46eb579b804e0064068979aafc3)) (q (ReplayFast.packedGroup 6 0x111e0ed81cd0e5a12e41ac88c7004e00647f58a09146a1a6444e8a410dfe6094988881f0b7220447678a1b01d61a5c06985fd088d227628284f30c725c5451a81cd005600641b7882f02b223c40a38e0108de289a417c50509e618e423e97148e5b076c3968695105e2822396c89d0e5920be417872c913b076c463882f14121bdc31486b710da1ee4068898f297a25a2417c1cd03b60ce4013850101a20a64c0a472d83b65ebc346872c86cf231c1b389fc8e5b076c0e684f3004e140400c872d01a616d4223c1db039a12ec463836906da111a396c2cf03b6073425d88c706d20db42b8968d088f609c4378367843e5c0450441db9152231c22381db06ce20bc167872d08220dbc74f968d09e614041b4836d272216c416491e71166227406390e32bce045c794489d93fa27c44c78a010b922272459c8c70a0a13cc28084fb12ee25ec4b6855f2f5922a6417844703b6231c49e89490dfe5784495482f86ce111c1b78e9f03b6231c48c88f50dfe1344412884f105e106c48e482f8abe21acc114367888e0dbc74f81db118e0d9c48c97e111fe568c19988f486cf111c0ed88c706ce27f437f821f26f2208496c931d13651f0625f836b06de4a549fa4367888e0dbc74f81db0672231c282802b09e6009c280836909f600643e086ff01a20a644cf8977049a2524142863f02be0bac4df836704765ce23e0c027088e00641b78e9f01a63f9c0d581db118e141401584f30c7e057c3e088c12c2222a23e0d68b137e57844ad4447888e247c4178419121e06d434c84c106b2231c1b5836f11660874b9e8417140226243e0820b10e2058c4fa846f08cd243e417891f0d32111c1ac88c7121a12c4ad38417098200ac0108027003228044c4883508de203c4728e2113e922de20689f0905f247c223890f105e265c20c840d004e00640e680d306de22dcc1680c31142136c4cd84211fe1265e417891f121e111c1df81cd00560064c1688a109b611f40ac8996921f247c22380d106aa23f476f890e933710342378a0a921f1034487499786d20db41b791df242a110483949898dfa0dac1b79741105a192c326931713e9247e4178a2f088e0ce4013850113f2247c4b982970b3e262414286e89313455426d9158923f20bc465c4f30a0216c2417c417088d1ba6068899a888f1ba416788c70a0a00ac279836900320dbc1aa84b50c7e057c9b8862d088e22a2409c2250e260314a1c47f18842590a38ec5bf0b826064b8d89888dd3253c1ac88c706d60dbc3f8869713fa2804ba089f91166220c25f8699276e247c4fa4697918e0dac1b789a711965c6c34b8a39145e268c4628883097e06d4071822514461c4ca52882b13aa4c64b9a88ee8d2f269c465971b129e0d64463869709821a6438e949b133e601446086e9105e038c2db884f102617ac9f888710b3e0fa451097ef020a11dc11088ec8e3b06d434c84c12e36253c1ac88c706d60db4268882b0fb61c7441685b90b82102c452982d01ba220c11288a11312265c98c847711b91c76325864d13121c746eb469786b2231c1b4836b06da0dbc515899b13d222f425f84d101c63abc2e082251bd2207c412970d25be1d942db83e907d60ac434b810723a6527c8ed49a787e610723f8c4111196269c06887f10b7e17244d147f1929e1fc45158a2f2c422094427942d12e527a61b5836f0c961934c0949a7898a253c1ac88c706d60dbc4fe8a012e8227e4441869913ea588448fd4a5103e584c4e447f18fe20d64463949b2d25232e4a78359118e284c50a8a0d097e220c34c981909a219343ed882d0b82232a463c91f118e27a248fc9a7144a0db41b78cdd123e12cca6b491f86a6247a463ca25147a28144d38a432c42207c408891f118e0db4b7d8a472c3a28c47678411142d5bee5128a3d140a269c5219621104a213cb7d894f2e49269e20d88c6923f231c20d891f305e28c40d889a7144a28f44a7887f029e03fac17c36d06de33744f489a7144a28f4b73891e934f247c502850509e6140427d80c712f9231e463982f144a28f4502822509a620942db80c5281e269cb8d94c1142d60be28284f30a0213ec4be57af86da0dbc254958509414a7694e9574944b105c51254d78a0a13ccc174a258a0a13cc2068a17140a60b445084db08de2894a6b8a312f5e60be31c982ea9af0db41b794d6b05f2814521836906de291c2b8859b23f348d48fc843f249960b61da982b89e6009c280836906da16c4977921eb0530d4c4f1582786d20db443789fc81d70dac1b680eab04b1bfc9bc582381a223f2c10c5c10b7e2374b8d88e89fd70dac1b7864b1fd5607e805902d05ee40da89cd13905ee456a751c2251d45601e1b6836f0eca536c3499806b03b0cc419b80feae6f4e4490d549b86d60dbc325864d293533863f987c1077e5cdc6704a1d8986130450e57a791d205ac5054e1186d20db470897a6b00703940719802b03703440138501052a6056279850106d20db42da968d072e6052c0cc36b06de272ca528a0a9baf0dac1b78dd6b02f1bfc1b5836f0ce6181c7f5c64d1fd526261b5836f131252944cb57e186d60dbc325864d2fc16056bf793911142009c8908aaab0272874a5289ceade75bcc410581181a22372c07c2cf1181603610681a481d703ac205580b86ba6026068899eb00f28ac66e89e2b00b) (q (ReplayFast.packedGroup 6 0x13cc1b4801906de18fc4da862d06a60e02176c3bf06120bb21b3c38309690bb646386ff09a220942db88bd05da25ca184c41b01b10bb606294c081d728ac1df8a1281b3076c463836b06da0dbc17689e719ba28bc2608309129e28e41b39755294a27541ad864d09a2207c41580d9090e12241df8765142a16e4075840b2e6a231406e88ef044a4c6206cc8c705da0c244a78a3906de0db40ed89e719ba0d9cbaa84d11046217c1ba80d906d20e0c8ef436785da0dbc1b38a23061228e44a780d906da076c4f38cdd118e0da4268882310be0dd48f4838386a612ca1bac36b06de52944ea864d2e6a23bc0b4832f2cda19ca1b3c2ed061228e44a780d903b6279c463864b06ce13440a0882311de2034401844f0892058c09c81a5076a06821b3c62906a62912184c2ed0612103450a430981b20bb41b7836d03b6279c66e8a2f0a0a13cc1df83092eaa11bcad396c70c724882184c36f06da485426d921281b3009c00c80d905da0dbc1b681db13ce33741848a39123a0dd406397ef08de5d5426d836686eb0bb41b7836d03b6279c66e8a2f070628541df830914720dd426d8fe487070bb4184840d14710dd61b4836d213e0d9c237975486130bb40ed89e7123a0dbc1b68cdd145e59d44bd42ed83b60da41b6836f05da0c2422388cb243e0e5c1ba84b519ba0e0c2b843758612076c1ba859f06a625821bac36d061258744658369088e487c1cb88c70c8e107407c811707660dd4af997110b7e157c4a0437586d20dac1b6836f142628ac1df91e32406485c9148f5d06ea10842af8d368c8f0db41b4921f072e076c32395f33051191eb8d836d06d2487c1cb88c7300a1704b88855f125d15c61b5836d06de33747f389e3041e57cc2dc85bf0816277a223c30905da076c05d80270032045406984b106a6278c20e88af1bd25c6c4c6430985da231c28284f306d20db41b786390ae20c24314859b0afa480491d844121260dce08a953c86131414279863905da076c1b6836f13da3374259872d09710bb6463850509e60dcc31c857105da0c242cf898286e713cc28085b106e50f1692c8fcc86e70dcc1b4836d10de0d4cb46437383b6232c1b983090707167c4b0437389e6141431f436786d20db41b7921523d20f9c7f8430986d20dbc8fc42ed8c525b7a14cc3e52de65a020edc367088e141427981db0c720ce4463802b0042009c280835f06d213ec1b5836d06de18a418482ed01a20a64132837307060d9c0ed84bb088e231c314850509e618e41b4836d03e20f142bed22b1fda47941f48fde878b13cc28085b487070d9c22388c70c52141427981db0c72606c1e283832e290f1646381db088e0d9c184833900561414176862909e618e401080270a020d7c1b484fb06d60db41b780d10532099426d8373a44e48dc8fd920d2332456c898860f024a0dcc1ba85430afa3d4a184c447118e18a428284f303b618e4015836900320dbc18483c52d964dc4b8a946302b208340cf93970e3d0f161848367088e231c314850509e6076c31c802700320f14b9f84db01b25d1a1e2c30906d60dbca528367088e231c314850509e6076c31c802b09765ebc1c1888309050e0eba381ed286d0c261b5836f294a0c241b38447118e18a428284f303b618e41b486e90c96191c32489e9111a0e0c25983c509b647d21e2c36d078a16b626d9220878b13cc28083bf07ca60642d6957287070d7c1b4836b06da489c8fd920d077e0f141b9953b07051ba61b38447118e18a428284f303b618e4280836906da1ba491391fb07ca16d492646e986d60dbca528447118e0d9c28284f303b618e425c84b30dd207c470846e9943a1bdc34a83590826202c506882f0eca1724374482f8c521bdcb4b480b8c521bdc4178a0b1d9e2044405482f8d2a0da41b6836f084221c48f6921910220f9443686b286cf231c223850509e6076c31c836b06de20bc1b3973f13f218a441894a513ea5db421084db246122a6110971c86cf0d9c486471f86ce231c22389190c521bdc34a88a92e021adc0fa871e91530d9c06888fd050a23e244ec7f522f520be4fe88c7105e111a441c173255920c6463844713920cf44d9482f8d2a18a437b9464902b1a5c43b480b90da59f23dfc7f1101621c234bc7db09a1111e0ed8a0903b60dac1b78697294a289c1b38923118e14142798639088e28d444188710842290440a880d297623c441784170e5b38440f684db286d111e0ed836712460dac1b78697294a289c2618447118e3fac1ac973f0e5a290450d86ff0f7d1a5e0ed83671246111c4638feb06b21a5cb9f8a41097e1bfc3968a1b0f7f134440f87650b9203444d5472d83b60d9c49188c72e7e290437f84bf088e3fac1ac971b1356134440f8765081e1704522469783b6275c1b38923118e1a5c5208a350e5a1bf452280d1082626ac5048edf14351cb606889ab0e5a17242e08a1b08262912396c1b50982111c7f58359106220b43df880f067e1fc41428a2708de5fba34bc1db146a275c4638893103e1ee4a3989c2888f0db41b7868d0d32560451a438182be4dc21b3c1cd0a0a13cc0ed8639118e00ac1b4801906de1cb425c84470d2a1a5c4fc83672ec659e40ac838113e91a5e223869503b6073439684b90a0a13cc31c88c70dee0da41b6836f0c52489c91b91fb0d6e0f9c22096eb10ed) (ReplayFast.packedGroup 6 0xd4e01b96c4861303ac1b6904e85330db41b7974c82935fbc0a4807d07660a62166c6310af90a6600c80d909020bb427980d1049a479c785808d0e0203ac469894302d65a820a4d7ef09e6006412680eb01b200ac06891e709020ed41d9815d1e163bfc0a588d2811b0d4c166814900420a6427d826301d6023417680d106120b3c45583831172229444a816d04a25aba184c417301d02361a988c505322754166814901d60bb4184841901190d4e010829909f6098c16680f906a64d6c06c8481076e03acb9b438381b21204075856d2e6d0d4e0a4835307060d4c06c88a1090211ec17682cd029203ac046ca23147223bc329816d294203443a089a30f5e02321c1c0d91142120423d82ed01d6103c1c19803144223b40b68221284d0e0e075822501a20e0c4c997a711d2038c9fd94a08707089499383818b6e2094269435381b22284240847b05da052414c80eb13aa27344e988e102d60894a508747081e16dc99389ca859b0a640a4894d126a0b3406c802706d200641b683530902035449e85fd243d0d4e14c8149129a24d4166935b06a50b361ad80eb082a0b344a0892f098a039c17683090832250c469894902d6194ca5082230e821d14404871710461fc40d5930d128a3f9c4a9414981b201f4450848100fa228414c80eb01b20bb423d83530702106c4778a390292088cb24814b13810e0614c8383070223bc04288c4870301f445080d908f60bb420783808707238404288aa870303ac0688381010a22e446088a50446094426994b3297d0e06474889511da2374112978727da134a1a9c8a101b211ec14c80eb11a624d44a48169044659240a589328533036406882990cb6141401584f309f60d4cb539637070217fc320868487034e448f3894d06eb0ecc7854367ae463d321a9c29901b2034432d8505005613cc27d96a707721a14b1b8640853303ac7f791650a0a00ac175829906d60dbca5280eb23720db466e97548533036432d977c81d70364075847b11424e4420b982b076e1a2449e90a90cb61422075c29901d603640158021004e0064ae28353090223b444a8225081e239447484d3104a16dc28084fb09e6141407580e511ae0314082435381b215b401084f3004e14041b484fb00320db49c8977d0d16196c13180d5215224f490f909f0d9216d214cc0eb05320c2446988e1064a237a184c0d9012a1204450429981d60364282802b01a20a648f382cf0792076c477963711b2237410a88f12d465ea41a28cb511c50a6606c865b09f60c22075c0eb01b2141401584fb05d60a6432d830981a25a9a176c7e901b10a6614c8933064e24d214cc331065626b2132c0e527d508fe7758f3483b7196c19040eb869e00ac0c1801902b20d441b7836d19ba1414279836b0c8203aca5281db02960cc411f8923122a2444318842120fd08fe015801902b25fa428284f30c82254ca2e84db096d076e4e188ff137626dc10d81b127b2206c3ac85ee81d714141a884f30c8200ac0c1801902b20344010836909f60dbc1748265204a03ac193830b11fe1fd40a3903a81d7141401582e906a213cc3208183003205644eb8901135a18c40a3904905de093481040d981b2076c4ed835101d5076601b946c81d70d4c0758693061103ae28284f30c72231c314823f05da0764075829907ea1bdc26286b710da1d94322864b06ce11bc4bf436781b227d2176cec709b63b5214cc36906d60dbc42284db241908fe46386290dee08fc07584c503b60db41b789e33016526c66e8a2b0d261adc43698070b92602211fc0d1118e0bb44498821108e208c42f97930dfe08fc1ba968e847f0dac1b78299294a0d9c46382ed11262084423882310be5e4c37f84cf0a0a13cc31c836906ea19bc8f3893304f209bc796912d047e40921bac6dd0d6d0a6646382ed1126208c42f81db05322714326968f065a24e214cc8c705da224c411885f0fb61bfc07584c506da0dbc66e829906b61934b47832d01a20dd4416869312890dd62e4892e85330dbc1b68cdd118e0bb44498821108e5e4c37f8299139d0d9e46382ed1126208c42f979303b60db41b7836706e6271466e89cf28ce0d3c48043738c9a0ca4b474367899e1414015836b06da0dbca52837306ce337417597f686e7141427986390056006424197ea86cf231c17688931042211c411885f2f261bfc35b86dd0d265a3c199894485db5e4c46388931046217cc0b89c30666254a075c8c701d618a41a940eb81d603644fe82ed06a7036450442ed85da0c2606c81db06da0dbc4ed8cdd13f10bb646388931042211c37f82998d261ada075c8b701b303ac28284f306d20db41b7863f053203648ed91e50886585c82e40d981b203ac27985050c7e0a641b6836f05da4864222907106e63f8a176c36906da10fc220907706e617f42be429986d20db41b791df242a10fc91341d986da16b491340eb81d6105c06c40eb83b60db41b780eb19ba278c14c836f06da33740ed8e9f120a087c7f381ab118e1bfc268882125b20dbc1b68cdd120a258406381d88533231c0ed836f06da03ac66e89e30dfe134441285b71042211c06c97af13da1a3431486b307d2103c20d89df298222ba075c0d9081e076c07582ed13be28341b388c70dfe14142798369061218e450d86290d260a648fd430983b6277c46385050056)))) (q (q (ReplayFast.packedGroup 6 0x38ca282c3352b49140630a933689f709cc88944f384365be2268c3352b61133614e8f308963007c4d7828512b112261df975a890f03142cf938285331c0414c4447843e4c3a211cf151e4a09ac7ad43238df20c8a1fac03d29e90dbe11b82332fe90c8e2f3947e861308dc119937e82af007c014c2ab25c9007e014815706460dbc50882c9117e03944ba8947098a08dc119801f06aa0d4448b89bd13c203040d7821d06b20c243ad89d102c60c6a00fc36f0052055c1918a11059222fc0728975128e0b2c51b85bf046e007c11884f50a0608cc00b8a3f0b5e1674a2d8f1d122e025c1a7937f13c226f418489d086df055c164836f06ff08c4119837f076a0edc854921a86ff08c4119837f07660fd47938f1704ce5cba1fac23304620fd497e441584da42721fac233046209ccb9743c38abe17b21b7c36f124d0dfe11882331e150dbe0ab82cb1136252c1bf836e84cb08940428264878310f4241438382ea5eaa1bfc3550ca223ca1b7c92728a225421b6d01f05e242fa1afd115239a09ac865431da21e09ac8e0402982ae00a420b84190646140c27a85b12f4600941ef84f5002e49f41cb921e805310644588157063a5ba448480290462005c4b280c11362057c49d823b029e3dd218ec323063a12c420b85ab06be11ec11882352f462aac4b2435f8962105c2d589ff140e5f541af436983de409a1afca030c5255cc2ce8964863b0c7420b89fe864703d42ed84cc863b22c411b8029003e00942818233046a005c1ef89ef098a16fc072831d087a27cc19184cd281a1bb40b1820d02e613743d9834d11ca11ec4fb89d90442280c1ac8699036a1bf4b7b4323846e08cc21e89f30052007c0128235002e083c10983230c8a1bac32d88350f660d3450188e513ee276437e816b04420d6434c81b527150c764e384dd116200a400f8025002e11bc23d847d13e6280c472865302da1bf419782212d0e26c2176c6530f7d0b3e1df87ee839305140c9c0850325055e4aa892d02ae261c0e483691315055e1af88db046e08cc21e899502d607244c58029046208d400b97f5063a269432282cf13520d5447d8157130a25540d78145066a403c9a0829b205d0b3e1af88db134a05ac17681c913161a5437b82cf13420db41b5895486db0d7c46d84c30392262c1ac887710da1f6c3b285bf13225684206899c859f0d7c46d82ed059e228c4968221010a0cdcb0f435f846e08cc1af937f130d0d7e1af898486d71be42ce86b486bf07241af898a86d32614184c2d506110636110808503190bb64c282ed135218ac4d281c9131608dc11997f5130e0d7e16a8955125a0c2611b8231064a08ec85a42ed85da0d5447d42ed930a0c2446d82ed134a07340148017066a05140ab8237046240e417b900e86130bb44d281c9131608dc1188233130a4dfc4c3895506520b5485a823b12590bb611b8231130a0bb418082f905fe42d2176c985039a07244c58237005208c4119801702be0bb41e4898705aa403417e903885db07244c581cd0052005c46d8157046e08ccbfa8987130a0c9c16a814520710b7637c93e8839326141a788fb005626640d88029002e0d444d489550d26072446d8157290605143ab8877135226142838237046213d411a86410c62607c810829d0d7507261a889a9130a0d3c47d8507005213d400b864102be053c3188237209208cc815937f130e0c2c82d402b839200aa14ac4f50a0e1902102c5d5058d06ce35e86d30d75062e00c9488830f051c0a58b9c82cf18142a1851d006e0d84030822b05e60c2ca4687790eee1dd43eb87270f961e8c3b18e772a4e021c1bb816705ba170c1e080e50316061c0d9945883f316346d241959666167459b41918cfa1bd20a4c1ed015a32f2075c4412375036629f851504d6158a068c271204902361b18543024a027a015c237046a1aac1a640278952128c34f84ba8033006449980d123ce009c015939107664282015c0d123ce00ac04682ed06bd0236013801901b211ec4df402b804e0364240801911bd009e04685df2fc65712010d0c523860a748a14019811a177c0758505005613cc01385010032052412680d1052a008486291431fde0a748b281912c6e16ba010c0d9090200820c8c0eb238500860468309032223b438084d1061206444768021043e07e40a480d9011a034446e88d3103e209496f884f108221ec40e88f080430644046830911da0524c10802b0042009c00c971911c906460a4808d0322088c987882b0e02065410181fd040a05a40b5871d2e321f020cac22301d653220c8c195061206421afc08d01d603643809631100e058c0b581db13990656bf18309029202340ca889511da3a8cc084195914201f406c87e5011a0654101816b2b7e22e41a9c7012915065604680eb032a58e44604195811a03ac11081950e8e1d142db8823020e4c3cc01430981b211ec20c935b11410a66112941282935fbc06c847b2fde05240c8c0eb01b20bb42408a2111da05ac0a582991182600c11081910e8e16dca1a89488533036400c848100560574476814b06120bb451083b3076a223c282835f06d20dac1b6836f0822284c4fe82991456337417589e307820f0c1bf903f20fa3c0c835905f05b60b6429e806306a50dfe18483c30782223c075835f06d20dac21284231dfe4134825806306fe) (q (ReplayFast.packedGroup 6 0x224392873f02a20734ae448b38aae032c754813d00ae353a09ec00d2b7204f42208d58827b010410a81a10252131c265837b04e222cc2418669267620ec3938089031204f2461c4f90c7d23061d98dca914f0a843b2c3eb2e25139e273803500c209a40444379914e085c10a82111c9e229c3b28e2b115a397c1bc84c9099656d472683ad0a6922e602b8e4686f3229c26484cb0eca38acada8e4d115a397c1bc8535887e391a1bcc8a706f222b472f85350602015c6ef4535a77236ba1bcc8ad114e397c3b28e2b00b614d436788b91bbe14dc18083790f4e36ba45cc4c9099656d47268443019514d645388b9019614d472388a7115a22fe2228e5e917b0d041ab48b9914e22b472f805b098e13246ef83011b0e36ba3b2c765114e0be44568e5e916711047564765914e36bc3b288b9024e22ca45dc01128bd22e617b805b2b96229c72f476580b6572c4538ea90eca397a459cddf114f229c0b088b2916f004413048b3914e032c17882ff1d52132c26488ad1c8656d402b8eba915b57ac02d48a780b6229c45686cd11660bec17782551b5222d629295cc9167229c459805b115a1b346d082f11bb6185c378863d115e1a22459c05b115a1b34adc93210d02095417d82f11bda376c30b86410a6211046f148ad915a37f417f8da0915b0bec17e8dd4914f585402d489f9bfa10fc6f14897865e0cb4a934895853a0aba444c217042a084444448918bf64d62445c4f7277522267278d5d0312370a416c7591d15205607285bf0b3a4e0a3f7c03f1ec90ee610a868126aa0ee40d047bb812200b2125c24b0a523aa23cbc13901911d9617b8dde8ca705aca65462f84460cd4a25462789fe13c42d8437b80c2018c1bd45a198a218ac62745998022554a2a0c6030c0a39acae88e308a0f194cb2145038df6205499544b1a1fa1236803829b22bd10f60229446878f53b413c929c86ff22540bc846686df0ac436f940286130304a4741578b8259ba012c02502ad0b367c88fd305ee3eea14ac301207107d637c859b29b9055ebe0801e827f1964343409fa14a0a7c85f407f853e43f2012c40f004900ae1bf893a804b055c09f81f500fe009400f809f12ea278448b80c100560874a078a290e6a06c40a6d2d92f19027e03f813f03ea089404f88f7120600ac1a889131242528c2d18908813f089400f809f029a0304a0787350b6e4b644129481052a2774b4a84b1029e065a14ac02b06a228ca0a6c95f005625c204fc225097e007c071835d036205344af896b11160d442e4898112b2520437d94a30d265bb4a33881f091a4e1c2b987650c5e027a0a6c225003e03046a9940e827f07d403f8025003e0d7444b88b5111222fc456821f098a039c2e4802b117606c444f83511192229ca4086fb29461a4cb769467103e12349c385a10b321d9404fc6270fde0f1c0a6813f0a82027a0fac1f500fe009400f8897116a22fc44f821f035e0a14a0d879d0f2e1f6c3dd94030da613620fac07f004a007c0fa8a1112ea245c142821d0182506c9df940e83eb01fc0fa8294854b0304b4a41f583ea089e1bf892683eb007c142969501820314484407f804a007c1a7835500fe23244c089eb143228fc1429695018a281a03fc34f004a007c1ae8237044e08cc0fa82a5142222444ba89e1137a1724142941b0f2e1eec19d82d513a210f4184836f143e23ac03f8a3a854b0d3c152837f126d0a961128695054a25ac9f789ee854b1a5437d84bf003e0d7411b82330b920a943ce882d28360a14166896f087a2574bc38926859b141c27a850309fa192c329897d06de2572152c6fb044a0a920fac01f116a22fc44f88ad0df61a54142941b0f3a1e5c3ed87bb280607d426c4025804a105c461891b059a279445980c313fd22ce10e93f7003d22c639a92d927c90b3610e801f005628b44bc81b101825e349e3940e852b0dfc49f4025804a140c1ef97a306aa37d4458829506fe24ec1188235072e2aaa14ac2951bea25944c082cd12b122c627a9750915f1494320407580f201d2455c56b0ace142a452c0c318b5228e240977c91430ecc34240f381e600b244dc2252e0112360d8821f091922562328e590cba0ba2421d53b070d1ff63fe8842912716fc670488f8df2166ca3f488d8dde1a122a6d55b291906ee2a69772803300640dd48838032463a2b4c0190ad11a8e00c86a2838700640e141b9803206e243dc01925790e3e00c838e8acb00642b2486d80325e122ebc0190bad216600c97288173006405c484580323852418c01928091dce00c8772905f006499c481d80324e0240dc01910b1202e00c930a8fbb00643ee4807803249820bec01902f900b600c802c8a17006428547f58b7e166c37c869319c221dc35947f1895a13723f7c237046208cc18090968fd318c435b47e5a0ae09ac80747d7853a0a847d147cb9f1a0a7c84a47c1a2060a6c7d547bf8ada1ece32c84750d111e8e7d2826b1f9d1dde10f86988e1f1be4387477587ce57fa3acc26d290d13ee27d8f288b5b0ae42d6474180865dc2396c55127411c7e2908d928e3b1454bdd408f82e2023a374c47f2f011af632a97768d7702aca4240f180320aac00f80f08d331beca22464784364ea22f7c6fb2cbd179e063965082cb08bc0b245c380864b2a2d6c58925ad16ae37f96b28ae3086cb0345098df6) (ReplayFast.packedGroup 6 0x874540437f8e1a0dfa4c2c8bf088a4dc2330d4230cc2142a478d56911e25a148784983888a3fea4c0c2232b1d25fe112889b0dba4be22dac4f10b6925f64b5896092f74ca41ab4979910622324bbc66d078d25d60dd92f092e70a5c4a3c4f7128d25c64978f6892df4cc4779496d92b218c482d496b888211147f949698c32259609a934892c33df47c5843f1f01257e833907492bb3df47c483e51efd256e0f8901492b3469c22291ca92ab11148f749538cc6197c28549518556007c1458347100e08524a7cf711e660a7478d4181aace03540c086f4929b162c10b494b85ea45aa4a4d16f23e5251e27f8666928b008c0c049438b7e594a4a0c347042924fe3628216927b36942778784927700dc28992828d3716d434d850a927321b4342493783360852089c66d0a22044a49ac0b52b2124ce2768262925f062484241e78152079a496c729000124ae37586849247177caa1492180a2508248fc40b0839247629685b092371bc428549198a264e9248bc0610a7e551a0cec19d0429245637a80d4922706e410a4911825600b2487c10d042924364868a4f029e2922486c1470296299a482c8070349240e2e494789203070c25248ff8d8a132a47ec2fb05fe43c2470c8e116dd23ee01d910691f302d405884e691eb132417448eb91d623d47f0829b22a123d614e82a11f61127624e97e48d471a8c25348f38d3e072a478d56906020bd48ca48e197e2301460788e1181123be85d82f1203123b617a82fb22c923ae7ca90dd053e42aa0e2d0af1f360a7c87a41c1838a070401648e98d0e195417448e5809a23660cc86f511b2034c0ef806c91c702d41f048e1a8ee520246fc6692cce490246ec17304291a9e1ea86a72f9e102a46dc34125e9236601286f5009a20c406948d789561372469c1752de9232e07882c6919301dc0398214918b018c13c88c4918f144493548c5831200cc044415d80460572460c53503be085245fd07b211922e605982149167196c34248ad87be0f742c584a49037148c40d975c914314ac36585fb295e5d74b4f82551951227e1cf83b508d522261a88cb880eb5cac78b400d801a01d2440c00d288d10f6006843c837700340dd4833801a5f1a0c5c00d03150646006819090170034bcb47dd801a56a22bfc00d0afd1e5e00696008ee700348be4019801a00623b6c00d26cd19fe006867e8e7f003476c4725801a50522ecc00d0bb11c260068e068deb0034b694619801a1862378c00d2f1d18ce00692548a830034bd44535801a399a273c00d2565137e0068e088997003471e44c9801a5072263c00d29390f3e0068772826b003409a406d801a01b2162c00d05890ee600692b8874300349a74395801a22021bcc00d10150956006928e843300343ee4007801a001a10bc00d0de90856006821882a31bdcb3d4129801a1864a5840c990da1a1a02dd17f181900360a8800d02520edc10a8ead0882016c6e180c91bb2363a10ac12902a256e4add8ecb088a370a108c2512eb105460a883ab001905460948e6e827b0edc3444129876a00361088d5d0422085c0948dcb04220e846a78255001a08546b5851f072a04f41bc815104ce351c2a588911ace0fac981415184220e846a78215001a0de491c83e702a2578c6aa412984aa084410a8d6b001a04f41bc81290cda09d438443a1872a084402d95e526aa34f41d6879726bd0956108800d00b600ecaf28d3c842b084410a8139076609521cac05b072a572c10a439584221bc46b58685075a353c1ca95bb088a35021cac21102a1095606482178e4a34f2108c217115a016c26384c9096a08441d681ef0729084610b88ad027a0034139803506f20954aeb876f0e4e0e841dc81832a4e08421dcc6f107710e8609e800d04e6085c45686f1087e11141d08183077322849aa43a186f2575c3b787270a4200d41e7952709be56ecaf48db684ab1324263805b09661abc10b88ad027a0034139803506f2132c73f85410a3e09043b7876d0e4e20cc31986690cda120c6e581830742549c7314217827a22b4006827306f2016c26384c9096a3b2c0e6851f042e22246e194cf00164a4a10bc1ef00b5085610a81a1001a0de41dc93551b965d5c12a866902521fba006c00d1be2003410b83a709cd085e39f800d1b42085c29a8dcb0d020eb444f473f9182085426384cb0a6a06842414535801a155c09c80c90a6a35ca392d5e500b514d66ec805a89cf378c2208ded2b7238121bdc769250e550a125c4f10add085e6f695bb1b4108461bc8e991cfe14841e7413d842a092c09c82170422393c1d38e47027a0ee445f413d8272372c09e8394849700346ef8d4b042e085426384cb042236bc727824b0906060c29a8e4706f6397c1d984e6879f00d413483ce89cf0de46e5975709ce392a29ac05b075a57940648d7e86f756ec21f8e4c849736bcadd8e4d0cd2092c34083ad0a6a397a125c03506f2372c09482770e110036125837b076600347658dc3088a015c737437b801a0de43788dcb0d0a0e5474180fe82a335ac6ac843f1a9d032e1d98686801b00346e580cb27660ee2065d5b9042a069c75680cb27662222065c379099613245978421165900362ab80cb1d5204f445c85571d52032c09e88b32b72003402b8e6a801b155c065812103120034138837b00660de402d84c70992))) (q (ReplayFast.packedGroup 6 0x38ac5864e99905e0b42741c56d16321a34a38930c9cff202c12882d522092806500823e967b159c2b58e6294a30c942a08331167a05842ab8b410b3a39fc8288a509cff0b2495185b31e3939de9f396a71192185ca2a4e638cf6398a737c1e1119122be57c834f15b9184e30986c1115d13268e297e70a820c0426482e90256414a735c3411555399e953925d08ca119c2a996029077431473391c284af00d406c80610a7e20dc41d926d0e4e095c75180869ccf0a8414e8fcb0d76450a731c3790de222ba66ac59d0bd132d620d8b0519aa2b741a782c915f232d45794da9864e15041aa8da916e1397e410970d108e1b7c1b54e4f8b3a0dac98985e89c9b3afc60b4e4780e2091c5184db79b6e607458d83331619390e2a08e31161f390c1988325161d390e578832717b9105620a8f169c7b38cc19394b69c6730642ce8c1c9c632c345ed8e2b8656317a710c13305d5375eafc9410824360741998dd6823f047c090918a9c2b418486982f522e935ce27f8d729c23405c8684e09887222fa703c4f726a60812702c14f02962b923f7d06122361fbc8f84e0183d208526fec1c3095137d65f496e717bd37c60f2821492bf03fc4af80ff17fe0cbc57a4ded9c722bea6f4d0e305f61afa593c145270d257e19b8b2692bb415c86482f522d11afe4ae895f07d20fac82e45af8a5615fc35f85ae9bc7161c1ed4ddf893a1dca6edd6d9026704cc09782149bb3161c1f04dd7864a2cfa6ead81d064e306a39ec73d2955372e2af8b4e9b6f2fb4ace8af0809301246db4dc3aa96123c011944f07c536de93f8daf9e0e14cc345494dad521bc22c3c587129936a60ad970a9b4b15044c44da198c62f841988b10964f0cb45934d93adaa461410b46638cc64eea67acb63065633d26c7d1f121061114922417988d611940bc954a9b0f251c10b424b89f2092a6bfc5c127fd35ce27885ae9ad72ee42af8bba9acf4c7c1d04d5d89da5f0a6acc01526ad353e6448c8318c62e2426b8c789a971bec3f44a41844654b24e6c6f71a9d22561f58d4a90f75ad4aa4472d8a3622521c7c87b071d187e30f8a408d4f1bf44e645d38ba61a9a03cc0790e5935562a982169aa70d94bf8470b8df21c2a1ccc0370731353e19796549a9715d4b1440a1845a02826a3c6fd27ad3506c0e917288f311e4bbd41b784e206da3f7c53f0fdd34f6009936a91ff106c01288fe9a63300c57d86d7864e30421f6c6d707d9254e4a98233063533861ed83dd09ee337600d826099974d342544cb9a35e3d1c03191c31e8e431428d862498b70f948da433d980630dc6088c1f067a30d2606cf3f07d63d32603cc1718a23024627833d18452cb637b862b0ce123fe40e88fe930b26147788a4787ca3be24c2c3eb07ce3d7245fd371130a4e3445f4773826a1dca522c6fb1ec65a021d2c6fb2de613621c1c38302ea11e41d281a69487196434446618cc2085a520c34505cd28fe05a83dc947b23241304a3b98d203fca5a8b0c896712442594a398dfe18b4b4c9378946f1a7c10b4a358436332a519c8dd28aa4dfa518d0c5238209dc7a34a2f84e6099c7934a2d8742097a0c5c65b03161a0c35e86c30c6e20742a0498fa5c2263a515c495096528a6893923d21d628448f74a27a21a09c479f4a25928a0852511c0232b2120ce41984950d591e7e073879e94433d248e38277218d16d627f85b4943f300c6008c0517e23b7c60342e3824a0b8a50ed10d218609ac8d44a1b84de09d484d47a38f463e4250cc34d06ad285e0268534942b01e40ba83908f831f048514a11808614fc5084a13853a0a847db4a1184d6246248bc271122d22de123927509da22da506c4ed273927464e888588e93148413487488c731b0c31c402d900e00b400381a4941746ac7e2829f227d28264f5823f04e609b43e58f1c940f3da413990ee93e325bc4f88970940b3bb478882a11e99280e17e90e2940309e4139915d13ff3e7414f90b093fb0a444a2873e93f3091c93a89f789de004c1ef49f587b653e41ee49f3a286470c14f8fca93e30a8403a49ef981e2c2419a8c5693db43b413c8f1693d742b44f5829f214d27ae7c8829d1f5927a68e197f92189279e0ba866693cb151c33349e3844229ba4f0c76b1bfd277e19b832f14f5254e4a9831e93bb254c83c49db888647524ecc1af270d02ce059954e93af4cfc25448ff8b22142a354c8ff24091a9635486a51155275629185b091ff23fc9ac49d398461a5462849d1809a06a24e7c6fd0ced273637f86f71a61272e28e85212cb243f2305c6f10c7d03262c2860b019127260568590938f1bbc3434137826e4b3a4e2c6a5069925064a0873e9387267c36849c18d9614ac4dfc57f0b5d26be2c689ae937b04bc47a49bb8d5657f24dbc0452b1210f24dac9990a8126ce53d83271495251600d89449363128c35647dd83ca1bd43ee801101a926be1a48292935b18649a4498d931a2dea4d5c16929f926a67fb866d1ff5269e0608ba2934b008c07b49a38de218fc27686669343232412e499f8d8e1a7cbaf886e933b1b1c10b499bac4e10d20a0c141154d26663758345063d265e57d8b73028a300a4cad0cd216a0be4807499386a2264693a824700263aca4c7c1e910dd252e865894b20b124ce93a8247002224ca4c6c0c72f3d262e42381b293130e841314987843e) (q (ReplayFast.packedGroup 6 0x1d412b83350b420d5431d893116f918ee19a835516fa051431d833516fa0514386c15b210d18ee179862f24ea091c00a805309e258dc820462f85fa056c80c45a18bde0de44f7425780ea168412b8af50c5e0d545b78147108918be60580ff181e16748e195330c52471212bc257160e18bc1aa8add06a22be40d796108c5f2c145838b090b3a18ac8e195332389095e12b8c530c5e0d542d58b7a8c5f314c111933d18a9095e12b8071048e18ec3178665097a155472c82bd1c06085a317c3550e1a20ec3118845028a18bc5bb483b86aa43148e2830110891c363808c4516fa05ac9d5463b80e2091c862863b238a5f9c18090531b9e3f2c14d82a1228657d48e1463b8e0201c4a90863b12a623b40b194ca84af095c62986ff1832193411181692d6d095e0388247218a3d1c468825706aa25c451788ed1089095e380822300e2091c862883b2382095c493862b05ee0c0460e89ab2c55095e0388247218a315c12b859d221e470c73395330e1a5f9a468c701044601c412390c511a20d5447889710c4626fc4768a2f86a253da4dfd5312e3a30524b8d0c5238a5f9c180835128de414a478c70118362df40b493aa91a31c041118071048e431446888f1124f4714a99863b238623b4b8e8e3291e318ac17b8301183a51f4623483b80e2091c2b792051076132a468cc1b18ae22d60b496ac8b43302458185a106aa2de40a2884582b6414a2d0cc4d1812168462891c50b3a54cc8e145ef989e0cd45814195832a2c1c1948af6832b0cd46ea40d9a59e04dcb1b40758cd201d43459197265a50fc0ca8e4323823d1c86284e50f9e1da48d7928701b2443c1dccebf24b9065603a868b032a0ee420d85ef1806302457a8a79018a2114607835502b6035c4b748458b4622d22f7c075232e0ee4bbe865b08361a2c311932d032a21144d988d10bde23c41aa8afb02b6035c56e80c5029e3e0a2f7c41b136608942f78b0915f6168c8c645ef864e307460885a30bdd2116bbe865b0caa1a2ca1f90c5232e1a2c42280710c810ee603a8195077230246058af50d16249c607835516de24c60ad86cd2e15249e2ce88b58446188c8c643b980ea1a2c9969197032a0ee445a835502b623c4bf68adc91e31b346d448b5877201d43458623232e065475f86f11c7a234445a8b05161232d44d993b7044a397a45ad43f2aba22d2468cb03064e39321dcc0750d1650fc9969197218a0ee42a0884586aa056c82988ed06a2202a264d32d232e1a242a0865710da580c146820487731a2c03891970de2190212dcd732ab901d60ca856d0772096c03a8c0918161c0457a822309920d545b7835109b2300441085d7835e4b640a38d448993302c57a8c0f0b3a16cc4b8815b03de48fa1bcc59d130101d612d83b90ace15b42b581610aae0654422867b09920d540ad807511a22c0c5828add06f25eb42eb8afc80eb19ec2b3856d00ea0bec1778f05208227044978237167a0a744418589206113260ca83b904b62114311856d0aae132433d856b0ada26fc2b38161116a5a74731867b2d3a15ac2b689bf02c21bb40bd8617115616245558dcf1bae25c245ace3d21de25c4177925b232522be8c995df1b9e39aa422c56d02c23e5c4e38541108a0d541a8880b02b623c2422ce3d0b665b0a12dc3b90ace15b42b58161032a096c6048af502c2096c49888b50cf622bc71589bf0c6a211245acc0b0e023e5c4e3854117fe05a445a835527562dba45acc0b181e16742d991c284b7431412d867b115e1b2c4df48afa18a20ec8e1825505420a747e5914301561a9615c96ce8a133d642f444c996062c14584859d1c9e142434a88ae8773159c2b6856b0aae06544938bdb17d22bc45f5822307722c3c32d86870d4a196c343862317de132445a817a89931a34a6243b9832a2fa4578856d17d62f6c49385670ad605842ab90c50772188c33d84c90d4b0d541bc85d7099b2db4bd68be289932fbcb068b6d069e21e45ef43b997b6096e7cb89c7099106560ca868b265a50fc7858ebf24ba0eec2988989002249f20cac55702c215ac2b68567145e3aa420a823304b65e4495196030036007403982bd056a0b2447a8a510cf609541bc85af0d4a281c55584cd032a0ee44774a5182c228bc754841504b65e4495182bd05920ad4039925d046615b42b58f970d0e21b452883552b3e2aac2c1891e94a315b42ab86a514a22cc45278b33032a4142528c56d064a294459d46a586620cac54e8cb1196632dc9db93d319a9096e0b08a2f1d52105411985670ada15ac32d86871cee0b4412d82bd056a0aec6d283790de21a942d78a071556133478b94b91c424064b9590bb05e20652266c27309993aa62b3856d0ad60584b9790c51d525e44951960300e60ad48a1829b1f9637c4164959e9d5308cc0b0865b2ffa38ac15e8e7705a138ae1bc8255137e20ea517ca2f1c5628bc2b3856b02c23d1cb9782332f224a8c15e801d1cc6431416488f52fce3a0e5868085151128be2b3856d0ad6058432d969d1d521a1c75684151cee3a0c31a8e9906f1105651784149d07058432d856b0ada26fc50386230aae3acc58e8a4d163208947578b0b1d0609540bd8ebb8c2e20ba759c33110f631aa756cc6906622c5a754c65b2d3a159c2b6856b02c25cbcbfe8e7705a20af47314e778cb60b2473b4e2b961e) (ReplayFast.packedGroup 6 0x15142ff8b3d2646159c2b584110752404c04783cf050608d42ab82c9135e0864343865519961224186835503de21bc5f08c33185630bc61b8dd704ad12265fb8c3118721224624430da02612d4368886f186e30b45b9830d185d29fe06c85ff034e05c405b82d105720ad42a28283046a155c9e18b3d035204e499185670ad6373c7cb86870caa21b49b4828f051a332c418839d0816375453f8ddf184235149c3874f0da61c043dc833f1849377e5bd8d7716e937566048c4116f2308c62489870db529fe5418a7f2f5a298a6e7c56b0ace32e611a8e628a8b4b5406c40b78bfe32a465c8545016e0b248a4491f97da247c5ee40b78bfe32e406c85b9016e1aa40d481270aae2cf46598aab17d22fb453b8beb0e261bf4ae04da983d6558a65cc0b701b246dc0d381712f2217fc35481a92786049c59e82c705a203e41ce811515562fb45ee891f197102de2ff8ca9016e151415c914905a102de06c85ff049646dc96a89e5016e0b246b9c9af042d02de2ff839d01b24f0c8db824b25aa279405b491f86522f6a05bc217290a02dc48f48df91be2fba65bd323236e137a63acc751dd932d675d89c6967b03640d491b7034e05c459e88f115ee015c8924b3d824e5e4459e4cb381b2069c0d488d183d605bc92942198cf6234410c428f851e0b1a63acfcf04ee3e42623c333064a31d2622d3b51e15306e356835703de128a5ffc5db255e03d4bb74b7791922622513d6e51076289c60683eb04e244525accf472d12021454744cd97d213345f54b3f9bbe085259ec4152e5d2c7e0f8956295ff564c6fc82c695f3031c0628a628ef3586c6f38779018a433a3acd2431ed247cc7fc912b0a261d640628de68eb31d6442847199e8e4704b4491a50e32443a518c27915fe28c257bcaf72e59020e9218f69225645dc923961b0106231a57bcaf915ee3c9a580d187054226a2579c5db15e521e657d8c37186221e460f4aff9fee0a7c8a94af984de09b47b34af784f209b4894492fa66224bc0c4829f206128c692182791ed127b67b48ef3053e3cc2478ca3113da09d44784af381ea0b1a41dc83b1dd209e41368fa8940328044f54a519606292c56e8b0929262bf2503ca4b15e62c0c57e80c52d290e461dd840f0721278615a90fa937f085c0dd86669357006c0e588c880ff3e8403f90b292e3144c28c91cc926300dc0208efe924f4164817829f1ef523f645588d18b12163412a48af846a0322422d1471e5e09c487f483b9f9e3bb41388fa4858326bca8696bb0582085c18c89408c9307ac086c04d13c2056408680068a9b1b2ca994549810a08844dc43b9865a2cea191c3b91e15095e2df8322826f52ac9688d9a81b301d406c81371b6e095c2ff8e4684af01d409b8db704ae3d1c06c841b0bbe2fb45ed8be915e258f42a491c109ca14543b492870ac21924ad145498aae0e7426894a717ba39645f2413781b2106c2a481371076391c2a683330596293c5988b2910262c7a2a6c0d900ea103c2a4841b16c6297c1128b4f0a9a2d6241dc54901b201d45838b030dfe17be20d8a4b044a103c26c8afb0bde2bf231dc2cb164116861aa8b648a93036420d80750a926074b1e840f1c72168419a8c0914f23014ad085ef818a5d822d0cc4f150a30f42a6c0c5070253022a4c0d90836095c2fe91c305423f2c224d51d237d04de2ff80d980ea03646db870d00ea03646db813715e22c6c58c855f00e217bc8e0413780ea03646db8137089228c45f54449826e01d406c8db714622fb45ed8be90a922f9426895a117ba208c9538803083e18b40a584488a93088c37e96b8826f01d406c8db70c76155c5f68bdb17d2088c038874d26ee152488791af09a2529c2a640d980ea04dc06c80ff10762ccc598855f108a015c93a943f048e4ed400a84f10b42257c81388d1269116869da8161287e015c2d0484580ea036407f813710762ccc2af8845115e43b4478c2731ecd234625e97531cb20b24595837d24c6293a457cb33082a4ddc2918a070b3e2ca2422c07501b203fc09b883b1666157c8e0813700ea18ea41dc075026e607403882470bde28c2386c23904ad18ee03885efa6ee5cba06cc13700ea03642f7981d06662d9a06cc13700ea17bcc0e8333064a2d8c59f863b00ae49d4a1f824702c24ed4008801509da13c41dd90270e1a297ca288b6b01b24d22386c2c9082212f41c8463b826e17bc1998075303a08ec78b841504f243b412593770a46149450390f111fa1674179901916d642ec317c3512bd917be09b823b04ad16862af84f3a352473c222905684af01c412390c483af0d540ad413780ea095ca9c81371812075c1aa8c0901fe2dbc57a96b1035e0d4460041d795ea54e44f780ff03ae2dbc11180ff069e300434a970083af167411186ff09e659149c288250cda1b7ca12413780ea095c2f781950b422c1c31d835515ba18bca1f813715fe1c3417d82f121760d4436681d715f104de25e86650aaa4b3c09b95dd0d420af410b470d95ba2c1c57f815b20320d4436682ef15f241040ebc1d7237a2c02317c35515ba2c1c0a7870d0c5e421c9da90f08c5f19b4317927502c2014c841470d85fa1c3231dc9ef0b3a18ac31d943f2a6643bc17d82ef115e421231dd2471ae618ec84393a311f918eead990f105de4654af68dcf06823fec14d91568b43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3435690e30afa0bf41868c0a8d5b122c6158c11186630bc60f8943180517760b0801701b62aac00b80830ada106416883a9110e159c2b582b9056e32e434386590caa259420ad3ad204d0dce15a84148377106c6784083802e0da404181a9276a0dcc55580832786005c0d484dd03de095c0418017082e4f0c20c82d1057206a4003940109ba26b4206901326461ab40d383bb142a01e427b84f9037626742ee46ad810606a400b84dd27864c8c46e94010bfe32a412589e5269a106420682d120260ae44ce82170bbb0d2460d4083802e020c1b4d2b509b9020e2ee8083276a50fc1b48373002e27cc4f6892f0e322c1c8bb84170d5a2bea38cca3113d91776041805706d20dcc4c98715287a0aac15a871915ee177238ac2cb2879020e1b98aab002e0dcc1b489e911e2105c20c840d05a2404c26e82ab056a0ae438a876b0d5a020c3788531282d1dae47889e915f64eb44f84715a43e37b2356c59f2a71164620b801689eb0e8451e44dfae3e3f3a1c8cfd12356473488a87791e990da60b08373155617fc00b841905a20adc15c84dd07520da4ad386cd11ae056c1c84369802e17fc206901308320b4415b82b9195202cc26e83a904964ebc1b48217290a0d2435684c98fe212443b5902686d30854375846109520da425c446188c225921c8c773204d0dce00b80db963e1372015cf0b056a280200bc0db002e0d541b9401781b246dc00b802b03524c8c1c8841b09921a2c99686cb24b6201450c44c981b206a400b802b27861324362853500aa106c0d3817125aa46dc3139335137d132620d8372872303640d3817125aa46dc00b802b278606a406d83910d8a0d444c482d10a6a004c02a955f266a0b1a1c8c0db06e716cc00b425780aa14d206dc5fd002d023e60b8c4f0652302200bc0d9002e069c0b881a9276a05549e193230ff600ac59e835501b607ac16481ef069e023c344868b0caa195ca278641052613d4298929b0171036e00b835501b206a49da93c301b600ac59e81eb03de0d3c047868b232e4cb465b86f105a20b1c320933f0a6221bc60f8c0318625e2461b408f8c7a0f3c46f8bec802f0e4406c81a900560dcc34581a702ea05bc8db925b011e4cb48cb932305921a2432b8257069a0d5c0af801700aa220c94d859084af13241a8825705211326a2796bf02bd0e460158373265a465c34580db01b24f0c59e81a902724c8c16891b725aa069c26f942b0d121bc40b882c70cae0e445f48beb16da1c04bff8be709524da4298929a87230364012802b06e6465c9e19323236e4cb426f82c707221a2c37881a9000e4b5406d8b3d09920d44366933f1996057c6ea805510de30cc53e865116e5132606c802500560dcc8cb93c3264646dc99684df058e0e440d381a90d160aac9d980db167a0d5c264853113d217766eb875886e7036c59e80d9035204e41b98be917da2fac5b686ff17c24c1c9c38bef035e0d445ef437386e603640d493b5155603640d493c3142d0dce06c81a702c64b548db8b3d035204e499185dd17d22fb45b68bdd17ca1bfc10f864d06e60b248bf89af2ffe13649e28be686e7193437f8b6d027229dc38997ff10462f9c406885f089e107c1b983510d3e275a1b9cbef06e62f6a2eec0d9046a0e4496a91b701b600ac59e81a9115e0b242ee83510e29177606c81a9167a00ac06d91b725aa08d41c888af0822036411a839103522cf401580db236e4b5445782c90bba22846278b7d18a630f462b821f0b7e25362ce970c9143036411a839103524ed401588a08bbb54844a68a0d0bba199c6b949bf937e0eea457c2d1057222bc6278b7d18a627463288a84915f4ed4450863d0d86268c10b48a193d22c048bb43ed942a0eea126c05700a609341dd84ed14290e4605589d081b7103c06d802b0d12196432b80d903521a2c0d3817127620e4206dc0db083603649e18b3d03524c8c1f691b70ff64ed44508aab17d22fb453b8bdd17ca2f6c11283290c5a512a450c0d927864c8c3fd91b70f170b2c1a78715935e0a4cb5d8d86899b13b4bca43fb80aa49a21f6c2cb099a2cf401580db01b2069c0d4841b004a0fec1dd837100aa02e41de871517d229dc5f18b6d17c2089407280c307d91c569da8aaa87f74ed41be8aab17d22fb453b8be317b2089437f83fa8a8b1c541ab44cd859617dc06c81a7135e085c03c81a92786001c01583bb00aa057a1e7d23f21d60a847fa40db81b206a40f580c98836035a05bc1751cb25e74131402b81b202dc2ff802b01b6104406440db996600ac29185ff016e03640d481270aae4f0c59e9323019246dc04781a72f2205d40b788af11424aac7cb85b3104e189c57f83512c6e332c50f80db04335e7cbe9829b2271032629193c3004a0b448db81a7114203240b889c72f220b1a015c2190bfe0364015841127860b442ed81a70f160b1a015c5ff0aae2cf401580db97d22fac5f18701241500ae26683cf01b202dc2b58567035208640d38545075200ac3e8816f02ea17fc59e82c906aa036c6eb89ad04aa5bc2015c155017200ac0f7886e899b151406c82190bfe06a40938557167a133253fc51d00fd133655584cc91a31b3425d4545822a0f3e10c85ff01b206a40938557167a069c4688aab17d22fac53b8d7717c50c362cf96f084af004c0af421994fe03649e181a9016e) (ReplayFast.packedGroup 6 0x24e65878bda8b1f17fc06c858f02ef5fd40ed865b02ee1a14aee83450bee150245ac4010429163e2c7943f276a03642ff97a5048e13c493a80150b974d24747458f8bfa17fc78580d9002e22d42e5841b004a25d4342853712724dbca8e89791f92163c4f58be917ba2bc45ed966906aa55da4bccc1115f630c4b348355132d25d63618190916b25d42ff8f0b01b20b2c4bc8fc922fe27ac5f48bdd15e22f6c45a8bee92f3106ca8e80d72ace1d640f285f7015a103c45687bf135925d62ff8f0b1806304457d8c31116a30da2e5c41b004a172c2e6897882273ef47d38ffd022640024b7c30b182d060606a801b030125b657c8b73018229f24afc9b314f1090e2ba824292b30fac7aa495793063e0a4a1c95920a924c66068eec91bf237c7e742f985f24582497d2eb06ed240e07f8c0914f2204c5f848f19e4209e4136910091bf3bb47e280371f4a14fc7e789191f8903662fe80d88e9b469c7e683eb239117be20790128bbb168c7ff40d98bfe17743a682cb0bde1dcc06c876b00f11dce20d8fc9144e103c1de861313d6282c3b9943f276a47244ac83eb1ef5184e5f68bd917d229dc3098be28ee73f244f5943f276a27d42478e8e8bdf0364165874d0bba17fc20d82830e2a45fc4d78f0b1f9221bc20785f71ae6237c1a78355131e0a4414987731b6e27bc01184ff0bde59c424448dfa2fe0a0c6db815b15f222ac50348a1a39e445c1388f4e8e9b17742ff841b0bbe0364207839b1142237c457874c908b30ac53e8c3116e6524c61b474d93d6282c9da897112620ddc3e3928711e2211433dc74d053e19ea422c4c9053e2112478c83b1f9e550c7e348df85960a0c38a8f0b185630d457d8c3117e6506c9f695a0915f38e46f68b2906662d3a455c6bf03123bc45238eee91432f845888c83190e31f4547887d810a1f4637f96088ee7115cb8342a598562fcc53e8c31054a2dca3b5c55509051d668e48c5b234d19ee8a3913f0cf643fa3a6d1cd2356445433dc9311e71177600b85dd090517be2d186fb0cf617bc6139661180117762aa80790bfe106c16585dd0e330d5406b45dd8176106c20780d72a3a0d3c0f5863d048a3c2c2ee8bef12da2f6a2eec5910bba168c8e446db883653bc1a780d68d5b47448a591ad1e9e22547e94687843a296a090c225043e292203cc0790242257a33dc5a30d2a2912309c6ff1205177647388788b232ff46148a87187e5bf4628456f815a03522b5d3450ac1159e2698739099731b4a6080e317e913267a6911504e2473220ac6f501a50e4605880f68487146c95b824286473d3c1808efe851b186421a424d8de24eba0cad0b705e6436a0acc15905fa0bcc78741599e7a0bbc78f4127a2c2430c17b91ac80f306544af402b8d9216ca00bc12700f20564015868b0a62005c8cb86f12c1e1372015c017082e01e426e8419081a00ac0d493c300aa07bc29a402b802e036c0158391049a2fac53b8db723863f2c2cd80c317de569c5b6424d82b201e4125c05711e1089e00e89aa80f3005c0ac840d08320eec2c8802b05a2036c03c9401264606a49e193972726003412696dd1e160b1c2648be080f3005c0ac85910832036c26e82d1081a0eec01582270d164cb434487b3287e4eb44ba80790646380453b8af117c2132c5b64227805636dc015801708321644206839101b65a220b8cbeb17de166c5f04159875200ac00b822702b210642b685670ad60b4444380db02e2500499181a927864e5c0f7870304961a1c7cb89c70caa21b423082c726d20a34254921f061b2a3c63f8b891902318c63c821d0db5092e44381ef0d9a092ca1584b90c2612a20b8c01702b2221c015830d0d0e195432c817111ae10d420a417182b200ac00b830d138e3e5c721802b0aae005c0ac84190ada10340b8830d0d0e196c32c80db110e3f242b784ad03d244dc51283dc8adf005c0ad88870972123c81344cb818625ba186c4190ada103406d888705a2089c2ab86cd02e2487c125c8870d9a19ec206856b0ace1f448098d931bc6161c12a80b50fe222ac65a89c506ad05c65478b1117c2321463e8c89010a08842df80e50df24f2a0acc5570056005c20c840d082e092c16884dd01b60564a00932303524f0c9cb88dd02c24d340b889e52f220c3426584ed0ade235c4ce97030e9a487c2a3456f80561d342a3856f17de60045f5456f9e3a34e41968c730b3631da2a3cc8717c20cb463844cb835207bc9e1802b0ade5a4426582c7133a0d2414184c918f2321c6448b890c525022186c6cd273d056600b8ca900560c3429283911b6e13747e483df07b6004c01187f1091e0562264d013243d0e465478b11190e2f841b9cc850a9231f2186c01709ba092c654802b0ade4ddcb48854709962674186837310fa36dc0158fc916222d645f0437389ba0d24a4284c9263d05660ac9026861b151c4ce93ae824f0da400b402b802e0da40154083822a07b406b402b8106005c093868b0832221c06d943f082e1b34168802b1bae1a2c44386cd0d12184485c82ab1d7e0eec92e87590721049e2ee81a9024e020c2b38017272e1c0c41a93c3264615ac2b68419004a0b440f7830d040a0b1c28589c70c6a25ea186c4190ad6159ca00840d272e0ea49e181a9000e036c01289e912ae4c8c2b6901305720dcc65c89ad0d0e3e5c254864510da)) (q (ReplayFast.packedGroup 6 0x1744b9945d9910621b42ec49f5890218f2359c6f70d6527ce12f974b263e3552488c47b0d1115ae2b58f6b04ea3c62463c3b70351002e393800b011115fea9997d90cfa15fa40ac6f910291a9e13788c68b13133c353428f81da0a3a161c5890585210e11b891086c70d8c42148c1809a23024f8c703034127be747807504de40920c9c337032527b67c2900108863fc24f2c09b29ea4cbc14349d781822e82352c6a5042d27166278c17065e2c0a4e1c0c317c1118e2318214937f0e6c9574121844604824d9c0c118c526c60628a6685870b0cb3949ababda190c0b984c6918f19b446349a589f2197cb5347bb81261eea4cfc5db08390fb67a78f3f087e3d120d3c3ed034d265e0298534932704cc172498f843a030c9c14983a1024904221922c91570784036471f91561c7c86d851121ad25f622c8457167d25ee32681692c3d25e632595a292df1b7cb864141954a0504527496b8dfa17aa4b0c6ff0ce5257e9798535134a057a49cc03700823bea497d2d30839247e12e8e6f25e502c605895908d4f1a9c37d87011a6903ce07780f292075d0cad648f3886a4d24511962691c717042df8bf4916b360c45a48e1a3120f9c7e141e383c6085246fcf0100ea3adc812415d8026057245cc2212e9d187634f861c91571c7c28f851523fd22866b382608f173d8441982770f15186630c934c906743dc87390d48f17492c8fb843f24651dce2af85e8894706fc2514715886a5aa414646618dd61bbc33046db8b06238a174c13305d11ab6579925d255d19ee77382791f39199e1f383eb245118be0bf8665167e52922f9c58b2575177649785a88b23097c1d086a10b2116d627684f709f257b44ee459184be09744d083a100360074479456b84e609e487944cd83c24d8203ad0e923d641f421f906480b301641528074899712040d442a58902005a089d6e11ca603fa02cc05906aa044a02cc5fd09960a9431e8059099a103c089807502a65c840c182cb069e17dc00b93b503c21c240cd839b26fe22ac39f86f510de1642266c2a5022601d40aa841b03be238406a44cb822601d4152815500b217fc0c1841b09961d342b78758899718f447388a123a246b48e791171e9e143c01b806128d90a9603a81a100b24d840b792ed0ff618f42fb89ad117d059e4b0896b1faa3f7a02cc0750226106c012834f03de07c40f492ed03425dac3fd878b02ce4e8c02c80b90b0616d4a9a86671065059e03a811303de5dac0f8834f059617fc20d81670dea1c544788417081e023c11284d3104a16dc26580c5186e300cbc48c1e82cf01d408981ef25da07a43fd976b0f1607c400b9321059617fc0c185df123e1ab42b584db0ee619ecbcc411391be177406485ff00ea106c1a8816707221bd44b682a50be61b3c365880b02250a9615288de87234dfc9ed865f0c5e5daa152c0750bee17fc06485dd02ce0d44165841b082e5c8420782a5133e085c26686db072225b45b680c314ed0e461a883911bea2db21c8c2cb08360e4448146db933e085c4e1886f0de2268c519937f237a44da1c8c6cd072212d2266d3b5048e5dac26643918596106c2a3917f092e123c1d7896b12c222e497983908a8f280c2be42a597e6151c60f82850549059e7858993276a4e8c0b3976b0db515ae7e78fc51dda3e94289803700c214fc2b548df819217fc1658017123e17f446f874d1f9245fc26d87738bfe1dca46fc41b0bbe237a48fc0751e164ed493a943f048e4d84976801509e21fec2e545dd8bfa1772478ca8514f60ca453c4845952a030c5c848139fd20f947ed45dd882e1772309cabd01822eda2eec075059623c406485ff083612ec20785dd0a8e21bc1de861310763cac1f591f704de44722a3c54717c23114bb545dd88361c544b688450bba315c5438bfd1026314238acf0b0e2a059a184c225061123c606485ff0836177c478874d123e237e5f0896d11bd247e3a685ff1e1650fc47388a091e3540c00b48e1814e22e649b8016915b550425448ab842a26b405888ac90f302bc45c46f5923e1b6e62380ff065a317a2c8c23f075e23ac50480372a4e1ca43e68e9514fe0dda2c7c19b0a6f1bd465e42ed82561c22136c4f72add01d620b807482ef3a3c780826d204903665ee8bdf17ce0bb45f2407580ea17fc0bb80d880eb17f403a41e5982e30241938b0280eb163c16588790bee03642ff892b1c86106c2078075048e091493a93b5287a13bc00983df02ce257c69880c50afa1afc455818185fe2bd20b3cf2b10760a7c47840758b1e0b2c06c88790bee17fc4958e430d0a195c32a97a508363c2c29b895f030234c4062807506aa0d44368815b13fa23fc1d7952912f901d62c782cb0bee03642ff88791256390c20d8f0b12be34c406297a50d0a195432b80750a6e06041cd840f03ca23fc1d7823f11d60ef436d834f101616442d190071f823eac6cb81668db712ec528896d108a17744708327183907968bf89fd069e12ec43788448303103c20d86db2a3a060406b956711fe004c0f289ad115921e62c782cb0bee036403a85ff12ea50fc33e81911e1635cc346861f12f224e420d895f0c46103ca27897b069e21e406285910b4629147e0896f1f5525ee25d8357108a26ec1ed886e92f301d44ba841b2a3a035cab3834f03ca1bc40c887bf081e26b4a2792bb1361) (q (ReplayFast.packedGroup 6 0x10849098715057e1bca2dcc5df07f216e45cb86290cde21344b5859b171119be2ef83f9171a1bf4325885f135a19ba389c5df07f20e044e58b8b000217ae3898a6487032b7c1c085eb0d7b106453245eb95be0e042068b8b0bd61af4580cb9315ff15245b646bd95be105c1c045eb95be0e0420b83f9972a2e4c1fc8b950dde17ac24086888bd72e4c5ca88f715be0e0423d84192c6a29942068b8b01ca1af45cb85eb17111af635e86371d3117ae2dc86f90b3617ac429873b286a2db21fcca7f15be0e041fc8a25881a2e2a1fccadf16da0e0420c8a65010a08842ab85b901ca4c9c399873b0fda214c1fc85e9076e0ea406b8b8907ca289253fc481144f0edc00b438187022e42509c70113b74f546a349cb8b9e176c2068b91258a2994000838115bd1c4e1128713264e25e44ed8ade8e2716dc41287128703133c4e583811725272e3808b6d170658fc19893250ca601f44e5801687032e44111841b0b9e29945c580e516da02141c0810693b702145b649cb84462e342dc8701261e209442785ed08ea2e544d6c55f16d925e65b68b8306661bfc0008a65044a13644bc8b930abe18b453f49798dfe089426c88250b6e2e0c1658b6d17020ccc071810700fa021400b8adf08ee25e45c64985836618ac5c141578b36055c59a8a6482af000456f822308362e4c1648157170124b62c18fb291bf237c380963a91bf313437e8c4e9187569c0ad46a5a90a1a9244ec5750511093612a824c8f17469c8d190c6840b20141028fb28e433ddc7c4829d1ee91c7e19894a08e0704d4aa54131a6924d3409881a48d4f00ec92b4663806a543a319c2b5287903de03580f68c17097caf88a2c82e3375c0b8456b896209dc87145518dfe1c0464f405b80b626ea22ccd391a2e1674689409588b22592000c001012a069e1d980168003045c000411f823e4a4a000c001082215ac240868b2762069c1dd85510d1115ae2658000896b0d044c940d1874e005a000c01701a2043c00081550ed90346208972103520e9c08a800126c207cc97681a102de5dac0c1841b01f24c841a782c905ca12d4068454d888a276a29ac6dd0ce1140618d866320f1000608b800087b30f6420540018002005a25ad76b26c22682258c985144d127e9bd89ce816b02d424f97e4894302741e84489a052448c220911e8003045c0004425acce507c63742e785ca539c1734001822a0002141c9cb25fd009e8a290c7053a4722000c3b308fa009c00081cb88360b24a0383510b6503ae8d380eb20a9009e1648027287a0002013c2c90002043c0e5800122fe1094141810f2ed606849b089e102c605d41d384111e16140401384b5091221bc6158b7318222fcc2458c2f01ce0d6c94844258592000408781cb08220e9c000917f021e5dac4f08f0b118612ec43795ae8397066c4a0400188fa00020d5d76b26c218ca017c52f0b6100061d9802f083600042a6867d13810006017943f005e043c23b8481073610441d38001126e072c4fa841b0c4604e40d5842509423c2a212cbe317d22db45f58be1043e1c0438f97a0839743642408411030603e4500823f075e4bdc990853510de004c1ef96d509de182a000c623030603e4bb581a102c600040e58f0b107a1c0a0e5cbe916da2fb45f2821f0dea512a000cee521b2280411f83af13fe23ac49681cb00020d8497b893b00c6192c390859f253e55ec2df896b109a20342278441084a3e2408c9034861715ac51041cb94021a9a017c8df276a106c20888df021e24dc1d383b30736120423b802f01f2060c2d981cb0962561400382c906161e2a258cbef17c22f8c5f48b6d17d616fc10f966e805f00bc250c23305920d444d685b50b21072e50084b1047e00dc1d7402f8356043c00381390306106c07c93b50a6a3c2c009802f113a12c43139591269a106c95584a106a2072a44ecbe117c62fa45b68beb17da2f6c2df821f0e0218b4af9871f90fe0fac40044b18e3e27ac11f83af13fe2274475928325ee19b42cf84b0893f127c1f049ad85924bcc130492d940224b246fd76b26c20e9c20883b311be0b244d048df834205d40b7810f0836237c25d82c9061622fa46fc10f0592230e0d0817502de5dac0c1841b01f20d4417280d181a20c2e4b296a913590346068830a913b27ac4ff823f04f2284a41ec4ed11851a9e4ff823f268e23aa185d0251d1e3c0403a80010e421ca4936883d11be1a9c185889c95f349341f591fa942727fc11f88eb14262be4aba492d93fe08fc475892d29d928ce25d94c68c374dfc9ed861b1465145e6dd8aff23fe145c8fe4aff8a1e14449004af9a686000251fc4ed048d254e133911e8943128436295d8892f125c51f481392a6204c333c66707d2478257bcffd24920fac8fb4953a4f2199c80145af8dd616ba445d37f1116254a552caa508bd2af6957958d15e5284e28a85110a1e43f2496c92d0fb127fe8ae89ff14264572552d0f304ce44ba53fc823104a217c42797790ce11ac62f086b08d0f086c3434a51853a3ee2523c2b712a1159e1128566948b423c1f58f8694630f948394a279eae3d44512c3e91ddd0dfe72c837e920723cc4814a23882e16ca50ccc8318fa2a3c3e88c8681a33c040688074942f2f845ec8bdf17c63b7c5f34a15a35a0bdc8b04a07897e130c2628d1a94074eec2da94de9107) (ReplayFast.packedGroup 6 0x224440d817a89c3002c8ce807d034d002e8b6896b2182212479e851504660ad489e82ab00160a742ba84e50ece4a6448d82871f8600246d492b12091002e11982b5227a25ac86088491e7a005c8b684e105363f0c4d6904903120bec0058577839a558a2b0c1eb0b1d13864b590c110923cf413b8bdb10923cf411982b5227a0aac4b590c109ca1d9c94c882923121da4943916d04ee14547208e3f05f64124bd98fc3130a0a1c270857b0aee158c335856091ef45b411982bb12d6430417d89cb209121264b590c10a2a08cc15a913d05760aac8b682751246262c17d904913963f0c4c2829b0d4e1d9c3b49299250e0a1c27085630cd223dc6db466b8dfa19ac42449cb87460444ac484e6931708cc15a913d12d643048b6827512460aec5ed829b1f860e8c0889589033a4652491d16d12d6430402280471f86412414d84ea86f7145413b837b09c9222e28a827700c6198a119c88b0466248c79e93bb29be13b427b89dc9117262c4918f3d29be222c4598db722d9248e4c5919d12d6430403d918311161394274876901f2248a445c88b1f8625ac860829b139644f41a3834909e9248e9438922939725ac86082a10536467ca03913c9247262c8ce896b218209dc28a807b2306248c168400b92d6430401f851504ee392c949800b0edd222e8b6898b233a25ac860888b1e7a145403d80172306018c9589049135b07ac4d5c10d0b1f00042c7488ba7760e8ca6f84ed02e6222a4c5c3b32329246e15582b51235261604e809b23120ab489e497f875245ea4b5c96b048a3f0a4b5c16112d6015c8bd916d233a4c6c79e8279276a3a2c82487cd0e52322c8c189798736005a4b5c0bb00ae45ec1f588e1233e466429785832a99246e743913c91ef067c8ca4871aa3a1b3c20d85b290234aac8cc473d87ca4bbc05691888e2b155403d94948e270ed402c46f387fa0eea374c6171356573a36dc06104d2198a35ec83d0a66246a337cd7b0cdd1a868458a3120c519be05981f28ca7025410a45eb92561b42161d4850586085a234cb0d04461bfc2678669089a05ac2348a3b2896110ca6544698cd236da230c0470349006e1b484690bfa0fe420e85230a5a13b42f583bb08c24abc07a958d0db6383457980130036098c46e95bc88c311a42fe83f91f2610742ed852b127e03d4367852d09e2194cb87849b08c20852329c41d255e17ae1cf80168b733f3480082fd1f351596854807088bf117c7d78aa488d317f416883f9822e005a0fad053210e420c345952481ef3884175802301ed06d6a71801682af17e44ea413782ae2e4409b83f88367188c345413782ae2e4409b85bf144904de0fa8adf02ae2e4409b8469172a11fc41a81b3172e235c1a8899d17062e3c3748b870c8a19645c29653036a2e340b697da836711a45ca81b30aae2e242cd86f90bd2212c4239665170506ce0ab8b9103ea2b7c23f8b890d160e3c3118b970b361be498a81b288d326b437e81f515be055c5c88b8908d2000453285ed10a6212c39d87f3108e040c23e840d171633141df83e9171e235c4c28b9688d3055c5c8807d03ea2b7c23e8016871f20d423f86cd0d15055e0fa8adf00022994112838f172e4c3441285b702ae2e4c1658b6d1702038c083807d002e11dc2408b8d172a192c314937d04f225fa1c7c157172607d456f813711ee11a42b285410d860e3a234c15708d22e4a2b2c979172911a65b68b8517060c9409b82cb06a22e042c88e7f170d055e0ab8b9503ea25e456f415783ea2b7c0008a65044a4c3c40f87b9102211a45c288230f6204dc0ab835117062e1ca398b8f146e19645c696cd064a2db20abcb9702ae2e22234c1f515be04dc0b984690a8226641ab446983ea2b7c88c81370a821a8434f8b87171e18844388469171912f604283372cc50e3e2a08565116507d60fa8b6c857f05a41938a4083eb0afc532808503ea2e44111838f17264edc41188250e8a16dca1a82030b710e3e15f838f172a299404281f51722088c25e8475171a17ac3a2882309a517ae0b581f51722088c2dcd63f031d12f61c78b950ada07d45c88ebf170658fc5c283312cd10e3e19b82bf14ca02140fa8b910dfe0e069fe820329150afe0fa8b9108362e4c38082bf172a2db45c1963f06620b24a65865302d22e345c2847509790afe2088b8b16da07d45c8841b17261c0411189da83eb1af41c08623057e2e0420b8b8917260e3c5ca88870d9a2e5c0fa859b1316212a1c7c40d082e2c045c5438196da0e045c6838f172a0afc5c0841914ca038c1108085066e50a21c7c6bd01f20afc23d868b0ada0b4215fc5b905962e4c1c782bf17290e3e5128b6d05962e4c1c785b9859229921c7c221010a039408387330e761fb44298cc508f62e241df8b8f11ae2e5c37c859b29550e0609b88f707022e5432c8417172610642068a651716039410b838f172e1be45c48b6d0b361cf4a1a438187020fe620b8b928703106453282bf881a2bfc5c541378dde0e0409b8b93057e228c5ca42bf8702272c00081371726105c5c885eb171504de1c080010e262e4406b8b8908fa177c1fc86fd13962e2c53286ef0b720afcb8296c906fa0e4c8ee81368b730e045c485df07f21bf44e58b8b000229943778b970b72166cb64837d026d0afe5c6838113962e2c41a847d09565c145c48b8f077e)))) (q (q (ReplayFast.packedGroup 6 0x33e03b9093001e408436d906911c23e2c12c88a6801f4c6c0078016814309cc82d400f8db641a403b9093001e0fac474407b809e04542b7400f80f640841da8f090db641a403b90930a320d841d9839b10a2424483787c50f9214f40319299253e4ba41c48387001e09c481582451f1618cc81b8895019e3a1c2f1864f0f3e0a7c34782ae801f01dc84986db20d2146442887c925d21f3439487c5006e0d846e98dd1123210bc04381d90bc6178432580f901ca08840b59531105a40ac007810b0ae63b8c0508633206d028606780a10d1e4e2a085c07721261b6c83483611ba241dca2c82ad206e15d4050400f80ee424c36d90690a320d842cb8633206e0a7c0678f8b0c02013c007810a80f70ed478486db20d201dc849851907660e6c74a909120de1f1c13b853d00c64a1c91c960b20b60cd40ec4077a74601dc4488f8a80ef0b840d3902105c23c2484881b520b601dc2d9835506f60a6c03d903709de0d44434437b8db641a48488273210e1394b89813707361dbc061906f0e4e13820dbc5b30c4e559cabe80d680f701dc14d9593206d01de03b9037036e01ec7c541b78bfa424c1708f090c4a41a42ef889480f701ec122902080f717f48498077206e15d431290690a321d241708f090bbe0a74be6874107d61da42ff8f8b250e4244aa1807b036901de31290690e9217f484982e11e12177c2ff9091036e40840da88a72f923e2c837807706f506de312906905c23c242ff90910bfa424c28c80370e92177c319902b036e3ce415583eb127a3e2a312c6250bfa424c3bc8f8b0cfe40dc02b902105420b8478485df036a0decbe4906e8ef3106c33f8921206d19fe2fe909305c23c242ef85ff21221de47c59545204206d414e837b00f741bc33f807a8ef317f484985ff21220a7c3bc805720411de61708f090bbe0dec1c9906e8e9318941708f0904ee09c4810902b0bfa424c1708f090bbe015c3199069206e22541228f8a8cff189420d80d705c20aec6f88f090e9201dc33f474984ee177c1bd906f24ba21745ed467f8bfa424a312c5ff212113a613b8063006a198c92b86250f9e0dec11087670dfa54c4bdb4077853a01dc81b44318cfe005a170c3b5210d096613a905a821715bc83b40a5808a15ba007d05b06c201f401b8e8b105a005c3e287cd20564a7c9508633206e08b4a8380a5090a0e6c837853d00c60e24218800f089a042c83f41b5a0561d240da82e1072641a20dac2710a7e018401a96190ece49b412c876f0e4e4a7c03e906f036a1f3c1bd838909d2225c45c46db874e421a170c2710a7e018401a96190ece49b412c8769250e1dbc39385152c16021c17086db0dfa22a23a4d02b1142231c7c582a10536424c81b85fd0b0a2474834877925921d22463c8a12056231c4489092918f045414e9037124241a4416905a914340ac45088c711d33e2c470c1152a3a4232448c5fd1121231e28a8035018a245a450c5df0b3e424c955908c912316cc1aa956290bb0c5482d884985de002a40dc47101151c1e031870729d9201eb35958108161bacbe8458f8c2a02522b2c2cb1141142e8e591bb087e469a216c42d10b9092613882491d6d06f610781bd132d0dfeb8481ed0b1d08161bf8438836b3c24445906e8133206c2409443069e000401281a50352465c345932d042605d40b78093100e0eac16881b50d121bc44de83950cae0814163828f0a164cfc6bd954106aa000401281a50352024c4038099039a159444888491ac122466b082df2a2e12245ed859d181515960e68d61109215946074849a1b223bc17d82ef208e1afc7bc903b054257da40dc481118d12261338275091113ae00084ea858702bc1614811a4b623a23e1d14f27311e2650d8a1c8e7b08344a0446388c6085a397cf4f05ee3cda34dc60306c519ae01d829b2a3111a607f8c6908d2319a2d3c65b1ce60d241a0817a8b03051c0a58b6e8a17142c417828e8af7106c53c80c517b5148e4a288788a3f4cb48cb8da480ef0ad4084807300ee25020fcc2b50f8627840fc969b0a82510220ac5810d350a2e10981a4850f008c009828b119508ce000819b0829077628f803505fa09cc12040bf84ce169a005c00b221625ac86080bf04d209ac1198f3c817f15ec8bd896b218219ac8cf851b0a461dbc39787270e7a03e408b81151e7a3f0c27082a1017e460c14381dd2a1644f239ec96b218215ec8bd866b233e1cf44538fc28af70e9c8ca45238af646744b590c10a461d044bf45238af646744b590c10f123f0c844919f0a4617fc14d959322791e262bd919d12d6430408a83a922f614843a08789233e0a7489e80ab1bfe41242d3916c8f13558c1aa95048af715ec7e181150e7b54748cc457b8af625ac86082a1233e19ae2fe88108af725ac860874109ca45ec1d58f3c8a97011c0cf96e289d70114a1044e180c65ec2143cfc312d643048c488e111f508ce1db919c8017002c8ce854b04660ad489e82bd055613847e1857b1e7a005c143919f0bf6224440d867e850f25ac860916d04e600d428d829d0aea495c3b39299050e0264bef84eb209115ee2708fc30016467411982b5227a25ac860857b008a23dc8cf829d076245ec39e91a289c3002c8ce8233056a44f4155896b2182138479e83b122f615ec8cf8e87017e5da43c4457b801646749e6854b0bf6) (q (ReplayFast.packedGroup 6 0x10c23b5c2170d3e378a3b4c62b239d1d8e36182168ea71c8414f82a120150a564ca8295001e0bd4005429585ee0a523a4c7490f45033e0678a1c815302a497740cf8f12033a3a4c75304ce09d47d440a9814e02a40ce8d3c86bf0d7c3a4875307d643e413790a28ea73e741378f8c86bf0d7c1f587a28e93099c13a8fa907d644ca1b9cb11190e0dcc5474741857a54fa39eca6b17762ecc3e88bb68e370eac0684235846a23f2383c71b02091b6e178800a8dab0bbc17d90448d0f0bf4007467f80264a5a266c04724e50f261e4867f0a820e8426682bd27765dac97997328cff05cc88c86ed0cfe1204a2144cd879215041d082bd2776133427a467f936a0bb2333c21b2c45193e111821b176d165e110821b06aa29aa2a1c87900590e260b9801885af07340a38e05165108ae28c83e52a6e20a2034c26b0a8601a4021822b0a320d8474a8a1126a25c4c91c87c50b2e0a7494f926d0ec220641c4959b291a506c19482d702da1e6c188460b80fa005a304c01b030117763098c828b830ad42ee456b81ce0b42080c21d032e1d4c3aa87450b6e04040c7453f96f603045f5411982321ad229ac337289113468c390c4885f189487c43c38ba2267a189cadd029e2bd213dc6c90afd092604d8706843319344b042118aea13f2105c6c1074107f63f2902283cf162426c41d592aa49020e8c52f0303160c2fe85b082ef079c4878914821707f441092d903a903e6a88879881cf03e420d80e72746164c20c81170592005c1d992ab0616074207cc41b01ce189c2d993a30b26082c2088419021e045408b82c90002005c1aa83b325561b2c1a88e2101f23c2c085974504920c4c4c640f9821e106c07385b3022e005c1d986cb07360b2420896d70832000430588b30c5e120a073c11701a2104408a8117002e0ecc0739275048e004c27783df01f205dc7e484b104f2204a0bbc0f901ce091c2789275002a0b2445b93b5287e50f408b8017022a00040c08b11042211d49a481768423000459488af169e18b407e418181f2039c12384f124ea005408b8017076650fc28b82c9116e4ed411c820b08221064000841b044608640c0827b04221dac6758ce7142633b2108c4d11a2632b41088d0484f711d42e541818446330c65f8ca5142608440c080fe843322bc198832b030322cc65740f981ce082c2088115022e000407c8afb0446092207cd2750026091c27783df276a50fc29a86bf1f9206042be40e7841610441648001083603e410c80e7160a10bc13d8afa81cf086408b80170766082c208811505923c2c12783c30002106c58c8b1116262c2c38080e72eb21e541de856b07d1086608b80170766082c20882c90836088c10c82491e16093c1e18c7d18b232149e793ed261d0f0e08b80170766045416486088493082c20882c908362f846198c2b17e60f0c987881f06a24b7cb8b8c1e8433045c00b83b308220b2410c82491e160c2c79d849709e90926164821922fe045c00b83b321b20e6c10584110832045420d80f904920d441aa853f17b62fac5ef81370e0215660d78b268a7f08fc47583af13fe24ec13dc8e30b3e57ca124c22308360f0c13d8c0b187609245fc4219822e0454000853e8417104420c8115022e0b24000841b002e0ecc1d385c1043215641058c0918722fdc618853521b2092429fc86f275a193a124c3bd22fe5d644f5823f13fe14fc1938335049114d69da9275048e27dc327420b8ab2086420d80010592045c08a84190822005c1d983a70b82182411c943d287e4ed445b9275048e145c00984ef07be193c6608d0d1a0632ac198821119d222cc687855f0a6a082c8a3464f9f9212c40c486be8c13280478585dd8bba26bc27a45598432106c00082c9022e045420c8411002e0ecc1d385c116622c0c5a58b5516462d842ac859f06660c947958b63167622dc2d38a008433106c00082c9022e045420c8411002e0ecc1d385c1021e072c9d192ab0b66189c36583511c420c2c10c8c088b8331a462e8c8f19062fa458b83310ab24e8c9558a208ab33f243a696e5077a3cec24b975909ea09c4606883a8a6b0cdca5443c382e20c4a1ccd5a11046217c37f94ad0c9a48247ec431391c65c32187d2df0f5e1e0a13dc41b02e20742108c32b042108beb5d8d72842305a40738251042221041b287990f3a1dfc3d887f304fa09ec189830f297e33942ac86d50c1208bca76942f250a15cc3b1420b853e20ea0e8c41b01f210bc5f48bd91afe2faa0e7c5c10565046e37e83c282331b4c29a40fb89b607c4468405f813614641b0857503a2073c018928d09fa21441cc86f90f8a03ec94c8e870b8217b4429820b0236017c08c46018c2e583a1f4c60107ca0fa43128fdb074e3fda312cb1f0c020f948fb83a7247918063008fe90b26199c1d3921c8c03045406b81f12445178637789a28bbb083c39e43d78a26550a039c07327bd03be07783d68bab087c34345b58b0a4e6a147c5d5051d13f628c85dc83930cc40e444e189fa16d2217caf1000229da1bdc69f2ddd0b860ff96fe84b3088c98641d9810a4ef49fe41b592da04dc4e18a76826b006cac9410b97e22dbc57a8c0b1812170410d970c819f254c86b40a181fe0cb465840779072123c27f9137026a10ea007c07721261b6c834800f204223847c588a7019e42441db80a11e11) (ReplayFast.packedGroup 6 0x3624aa5848f2a52008c22b8dd88293136c30a86c90afe54ac25985f1032100c60c0803103ba02c61d38d8c8063077401883a901620eac02b83a7072613146e08ec11ab637bc1e68e88816304540ee83a707523b040ee83a7075608cc6ad80310c06091405884c50a22194c7628def1d1208a4031853d06c615cc75e81491d39194e1c981dc846707741d395571d5507763298233030200c475e8d91048a37cc0ee8767253e204c1cd8e8c83bb0774728465384663af41da8d5e8c130ed46a14493876e3532119c49303e2558c249410d809a07b4119810c8b8734fc6e68db910260f94001454b80ee3a72249c1810062360424984451ad914b61d98d94892706040588d990a9635c42498d8b1b1a136c2e18d890f8e1f8c3b8852c8b87123cae34493830200c420f84928a9706040188517092514b60c0803103de35f42a581dd1a750f366ba83cc8a2f04b473d438b898a130c1c54181816200c40c0852d074e0ecc1cd83b51cc2145c73a8d4d09861f92296c0b11d8a060429685c307523b022e1ca271ce914be1c9839d1ce914b60c08e6d07260eac7448d5b2a121f643b880571bde138e15084e4830302c401e852d09c606047628e890c121e1a0c0c52d030200c428e80b109860ed42978e931aca25dc72b452f8a3a1dd401e83eb0f0e1f1494f95091d023a3426084bf091e136c68544e38a5a00f4058852f07660ed47488edb1ac61e1c27188128a5f0604018851d0eea02c426284c1097e3af47628e9d091e0fac680840d1a1514b60c080310a3a1dd41cd80b1098a130475e8ec51d3a123c1f583fd1a010606018803d087e02c475a87870f8a4a7c0c08e8507363aaa0c0d50910263ac41db8d56816300c444881811032147405884930eea206c21f8e9b0b06209c2d88eb10a5e006c6f5839b076a3a146ab853d2a1209dc94f85c2892710fc6c540b1806222440c08819016214742618d7d1b1a0ecc1cd83b51b2a36144bb8d3a81d3124c32940b18062060440c851d0a5a160c40d86270b62006c058841101d224d432940b18b0616c400d83b50736189c0ab84c3016210343e8848f1d9a3a346af89771ca102c620e80b108de259240dc4c5097e106c2ee840f082e340c0628ac48a5b17f40188181103214743ba85b30d9e3a820c0c3a70a5a206c0c08e9c90370ea41c98e8907561314261881b2a120e140318d6290371f4c3ef97c51c3e04d62fe8134903339b401884c307660e6c1da8e751cc2353428887e592ee39123e7c5f11bf118262719508827f04fc6a182791bed04fe13a82731ac502fe238813e806300c477087cf1d4e02fc6b483b50c1102fe05f8e9707363b2205fc7e51dba02fc6fd8277006a1454a8487d9253e1ca43b888372a4e392caba83351cb91f963e78ea700623b842fc88268f9f1f3c6ce80311dc221c476b47cf817e37ec261803b0f9e39f41d58393075235a474b8edd04ee542469b87d90fa61dc43ef84e5018a5ee23e7c5210ee9177626284bf082e103c64740bf80623b8429784bf0bfa4d940c08d9d017e103420885b30fa258742ee80311dc214bc0c08ea726ca36741f387ce8fa31b9c26081fb04121b6425f8d0b192a2b3c2438d2a817f00c477093651b3a14bc0c085fd098a130405f8a2306aa1f446468d01018e2f023e8c0311dc217f4297818126ca367405f8a2309563b5a05fc4c5098212fc68e8c8f1a0616cc063961d178500c601887d11d4e0e4c73e80bf1bf601ec6ce83eb07fa1314a858e27053e31f23e8c0bf1bf61f4473e85190eea09146ce47d1872600c674b80311ad21f4494f87c5075639f43f293091b391f9605f82451bf51f46a8487d0806302fc6fd84c50986018c1c287d30fbe00c46ce87e50f8e01ec75347e5817e37ec0188d9d009e4a2473e4031898a130c0318385253e1f1405f8dfb00621e1c3e7c0571cf91e1e28c9500817f1f3c3f28e7d017e36741f588191d2e1e1c4094819817e36743f28e7d0f9e229c13b839d1db902fe3e787e51cfa02fc3b3929f10263a5c08a92a10f8e3a9c76b807702920e6c8134813898a130cbda47c787ca5ef205fc7cf006a146c05f925704e6397205fc8131dba045428d829d0f8e389c008804d1c6a003c70980bf1cb9204e3f28e7d0f9e392c272829d1c4e04540558dff001e0bd4220800b11b63ae23f2c7cf006a146c4098d9d0752014476e82770fca1d9c92b81150f8d1f961d48edd098a1f92409c81307523b72409c2a10f9e131427287670fcb4a7cabd83931d2d1f3e6b487cf0fa30edc76e47cf9ad21f3c6ce83ab1cfa0fac7a5908904ea39723e7c7cf075639f23e7c3cb030a3a9a1e5c4c5098215cc1f283cb25421f1474a47c7853a389c4ad8ed681f303e443047a3876e0ed498d90a889ff0a4c117873f09ee13fc0b989e68f3f024c048883112091d868a6829f23f91d3e43d8c6b1986168c67146b1a1860fac86545e39e7e5c4c788453b8bc6514c9c786050e9e1d8429d86b083c711f40f141ab835601623cdcf6f21ee222c90641e389ba1e6c0aa81530f3e078c0788001082e0b423cfc79b0332005a3cdc7f10f3606a40d288d3075605bc21b90268f37105c1aa80990c791e664b986a48f2b3584a8b82ef11da41021afc001004a05540cc8912819f0d7c067478986aa18f23c1c37d02c6206a230c1751226118496a4779876e))) (q (ReplayFast.packedGroup 6 0x2b0c5e080c31a010ff6206812503c603bc09c80310c461b84262820103f61b6420b847d0716235c25943c7831202c41f38ea0824b03bc01884c50982130c2068417071633fc0928d0087170624058803107ce0fac752802b1d4104969d6815b2c3a1374238863c81df03bc092838b106a056a1c5c031024a03bc1aa84dd04ab11ec31e40ef897e03bc26281250ae60f8c68142058062188c26281fb0db212fc23b847516aa5c7469140ef824a15cc1f1820501de05e425f92cf19d103be1fe840107fe04942b983e302f204e40c48371006212fc1c594e50932126c07783d513f6115c23183c70cb2095433c80470de5118e25f89fb02f200c4a3484e70cc2149437943c7897e343c018862303f61b641e34457827200c431181fb0db212fc0c889371a1e0f1eb8e8b4a87170ff4092857307c605e409c80310c4607ec36c84bf07160f1c23686591a1e5c7423b8b4a878f04942b983e3097e04e40bc838b0062188c0fd86d902ea2d2cb8e84751a1d0e2e0188623098207ec36c84bf08ca5f7423397650dd6083425282499a5a5c745ae4179898612fc6844125824a10340928031031202c426084c3097e05e41248d091a4a0fac1ea840f1b8e3b12124c179024a0ff4018956b092d05e6293812508020ffc1e38139016224dc124845702f109260188623098207ec36c84bf1a162d2c67484952e3a06446874179806204942008527126e0ff4ab58205031202c41f58e931d6a38ec1e687f9250a204c1c58d6526ea383a092c0312ad6081409c80b1031200f41b084c5098612fc809849308c614445078d0307d605e422b83b507663a4c75a8e3b1c463b6c6b28125049105e601881792fba1844a958ec48a2304e4018956b08c6124c26d8497afba4c82231c4931e76125c2bf8511226e5c0c231457f80620e6c0c480b1098a12fc68183eb1d8a1b24297c58310365f62288c0310736062405886230dc2131410081fb0db212b42558a231d8a0fac259cbb3174a341a1e3c0312ad60f1c24992a707365292249c0b1098a13042618d19140e12b425943c7806255ac1fe94a50162130c25f840d0822342456480c303de2f2a102c189016200c426084c3097e496c102956b0b4a1e9c0099185078e0ffc1fe840d082252946848d2515920fac0618bcb095e3b140c8863c878f0f7c2778600840b00c492d95df0926004c1e38617269a14442978205073a3afc01883510c7914be37284c503f6081c36c84bf08ea11dc2378d2316aa5adc66445118062496c30b95df0926004c1e3934d0cca04ac1ff879687c7062405883eb1da10f1e26084c3097e531c1e383fd081a0f8a249d5df069e49ca1f1d4a51a490f1e01884c50982130c25f83e31a3a3464a208471254d08ce374927283bb0024bdf418983ba08cc6d883c703120e347308493046639b2249c3b50766353473a81810fb21ca44628e448313124c0588189103610720c4c1dd046612fc24984c51b62000408b8b551a9a06247224493816207741198493098a1304206841706aa288c73c83631a3e34042cd8d20892736c42628511081a10642978493176514be262852f0a1e29b2297c4c5018e030c5484493829e124a288c03111a239c2287c0c5026d0f1e05884c3097e0f1c2598bcb140e104468480c3159112ce26284c3083210345df8cff01862b021e3c233098a130426183c7096610342568d188967130426184bf1a4a281c257840f1a1234a42d997cb1a4d0f1e1198e7086c712b4b3f42db874e1372119c1dd04650b66366803084b717f412d423387520e4c1d586e503f6081c36c80571dca08cc69f8db51b92367c409806304ee145429e87d9253e1ca43b888370112392cb5b8562846702c41198057074e37bc1d3839305b21f644098e8885b30e9c1d48ec10ee2138c76280311036096e365825a8467015c1d483930756358c6a18d512a121f643b8871d1a91077601880b104660e4c1cf852f1a9a077416c93b31bc2138c14d836285b300c41c9839f1a9a14bc27284b283bb0e4c16c81dd1bc10b6601883930ece4a841e38e6507fa124c3fb92992a16385c14d850f05b255e473c852b0bba38a216cc0310672577c71782db05b25fcc3668dc31cd1143e1c98e708927131425f8cc908322a8c65f80c518c908ce018823327623982119c0310466143c29284930fb21dc42f88e790afe17e42888e648927204c24945f18466124c119803127663784150851b0d4e09cc722450f846617c42878e788be308cc73a95090afe15cc732457f806214ac3e987df2f8a385cacc8e708ae717f4296c92d0061144636594fa8a1f39d4a8487d90ee2143c0ee8de105421a9c13a8e4489674ecc6f04457806214ac2c1881b0b610f1e01884c52f8a55c41b1ce171cf239c429586c92b2908ce9d88030830354244098d62816300c40588d6d03024ec46c041dda76600c20c0c0b11ada00c46c6839b1b0a0d8c69d803710261f6439481810306549c6be8273046506066c6852d006236340ee8d991b220e6c6c283631a76204c3ea871109b614640588d6d0302362c1e38483294a496c6bc83cd8c1e0494bf943c7898619a41e38d7c86c736346c880b11ada067c9d64233a76635c20eec0310d9600c42fe857e816336440ee80b11b0107762208d8b1b1a14b40c0c0310c2a0e6c6c295090fa61f7c0a48d990f8e) (q (ReplayFast.packedGroup 6 0x2c68e590c705ee459a045c1d52101021e4958da480631b0c31b841b004a18d440e81910836009440e82170cae15042fe803111fe106c05280168063195c20d89210156166497795ef00b100ae0df88ac800700ac0018e890766000c0158e8900620e9c730403182fa000c0158de51d223a2404580311c923a340868db508821c747428767029201dc95080ee8057022c058802b0736021a015c031024a02c41cd8ebd01a600aca788ec481630e6c05840879d5611040434125824a356c001839b1aa1049600183b5073e3a22077ce810f8e3a4a058c0031d120e4c736404f853a1392015d56525861f1a001c0b106fa000c07783bb000602c4027808b1d563b04a8487d30fbe034cbe287a51c3d000e001802b01623b12015c08b006217ec296802b0b5e541438c84c5098212fc0008411083234745aa926f1b59000e1db80310a4a03bc027808b000639a46a6861510261f4c3ef8e7100ee3994be28e17046a18fa001c0030162034c058804f1d55034e045854b1d79000e26284c30a320f943e3800325420e143e296048163013c07780b11cd2022c01880d31d3604941e595d31bd5049604588911d69034e02780b1011602b406992ef1aad034e02780ef016239a4045807b1bd6010c290811510261f64394877101a6549c12081830296559c6df8dbc81a709dc1d98eb0816303bc05883b5024a034c0188615011618fc3408e550302358c3ec80370e5204fca938c8b0306372402694e8827f022c3c2813e824b034c01886150aae144c29e9509253e20dc1da863f024a19a42b1813f1bba582c6a4417d8062574c04541258f0a022a069c0310a1a1494299812501a64a7c3e28e9510a21822092c12500621494295808b1db6189403b8ecc824b00c42958125011600c407d8ed0824b00c404583e5024a03ec7504125aa124a7c41b87d90ee21ca429e80310a66022c37281fb040e1b6403b8df300860ed46af8e4b2c1609dcb5b952681df00c429893630115013e045803129fe013a069c3b50301013e0278e6d0163022c01880fb1ce1013e0458441009e021e6e080831d79013e220841f009e0f343fc92850161013e1be808b0dce07ec10486d901de00dc40980630fb24a7c39487710f8a20dc0928e8b0312369c6e2823701a6013c6cf827709ca0f5c243808681a7136c409929f0f8a3a2c289807d06fa022c26284bf01a652940ee81f302fa081467741f38062188c26081fb0db212fc679847708ea09220eec4db0a2601f4045803109761b24ba485c282fb174c40388b5015a05f2069c4db011600c426084c3097e281c692840f082209ec6938dcd0b86166c0568d291d3e034a0c4c08b0062131426084c3009a043471b823724b604acaef8233294a531c0798d18824b022c092810d00623b3471b85250d02525a077c3b5011634fc0868d5e81630ed41d981808117062404580ef03ba136c10080310162077407781f309b63aaa100c4411b8107ce24791370e0507760ee8ebd07363a340f98ecd2a121f6439482011abe23147284201876a3af20f9c3b31d7907760458dc48163077475081dd1d7a02c40ee83c72f724a843e2808b031207cc1d982011b9107ce0ee81f307663b320f9c1dd078e09320eec0ef0116062426d81dd1b823a740f984411d5507ce058818907ce5ee495087c501de136c255849105b23b042ff81f285b303bc26d808b1b8209360c485131fb907ce058818907ce5ee495087c5007a00c4292824d2d3e1e1c76241dd81de136c0588189098a130474e83e7081a3402077c1dd01de234401841dd81de02c40ee841b081e131425f8bc31a06030c56241dd898a12fc0f98d03097e07740f980b101de104430941f380620f1c49683e283bb0774000841101de022c26284bf17862d540a38dc483bb03bc05884bf02f3211464140ef8116130425f80ef02f20f8cb3f8d0a82f3096c01840ef81de00c40ee86c902f107760188ec301de103c0e68189016200c431186e70dc2130c25f84af03e60e2c6848d0d1a220e340ee8ea50e160806289877483bb02c40c4803d098a130c28c87870b3a1dd43e295f703ba3a020f9c4af01de103c25f848f2602022c0c4837105b103be045818906e202c426284c1097e34740778d0307d607cc24784af04020b66beb8dcc840302c4297803083e7131425f84c11a3a06fc04581f2824b0ecc6e440ef897e13140c480b10062340c1f383eb078e3a9440d827b1d39022e0c480b1006203bc092808b07ce0fac1e38ea50d9210020bcc40f0b65022e01881790c2a4d341fe812501de131425f8d0305b2022c9f0961d041a080430a934d0dde100c235847702b5080610784c5097e340c205845d0939022e09284bf027200c431186e1040207ec36c8d1107fe00c40bc861505b2049425f84c51a064d341fe80ef24de1bb4202840b01160ecc3d9863c880b00c40bc8615269a049426284bf071a340a16cc12505b210060f784ba8117084c202808b0c7905e61fe812501de04e401884c5097e05e4681840108ae1b04254820f08c60e6cb35840a88c7083425f84c51a060e342334457827203bc09283fd097e10042628d0302f212ec1c68806880312fc01886230dc208040fd86d92b2e128c68883ff974a2eda1fec4c1097e04942628d1d01de103c1c58d0a824b02c426284c1024a00040f1840d07fa) (ReplayFast.packedGroup 6 0x1dc07d8d608097003c02b853124ee403c9b1804b0a363dec77f82a107260ea482684e920ad0636311818d03670e9c829418da0963a3c4a183eb07ca3dec03b904e830f187c1a18b7682db097c4d0834b145904f609e818b064504f67888e1b1df5046e1c680f50bb618ba07cc1af050a0dba05bc7430e8e4b642db93a681030204572813d031a106c5358b73010a19a40d9811a8103063420d81b3027a19a408d813d16e6070c2ae855b031a0b2c5cc841b01ae04dc0d98bb714d6061c05b8bb50c96241c040827104ee07545d4816d297e03e43da87af0b921714407885b0a0e114434d860683ab01f4bb593b5213217042fe89ea8387063420d8a6b03662edc112813d030e02dca538bb48367105c0c6c13d0cd22dcc6b58bb9030e02dc5da864b139e219443187db109e039c53593b7176e10346a38bb2830f04f45b983331739046e207873c816f046c57280b72e41046e0c38bb7023629ac09e810f16e5061e08d8a6b027a11bc2068bb3082e2ee40c68ba902fe199444f91b7030e2b920c6c13d082e2ee437e840d176619a43268b731ad6351c196884d173a217c3168670830f15245b9411b827a106c5dc800115ca19a40c38419176e5684411885f16e608f408d418780022b9409e88530fb6568420c8bb6827b070c0c3818d1772133c09e8ae50c9e4c3c41285b710461d145b98085286a080c0ea413d830e06345dc800114d62eec240813d1766039400b807d06a504f65dd818d000224241688481000203d42ed83c9002e024c048802d027a1bac4c48287073e03ba09ec481027906360c68bbb03662dcc03e841b14d602141528ae48367106c5358187044a2eec993873325be2dcc0d98ba904a20f2457242519776106c5358187044a4c9c39992df16e606cc5d4865b0e6e1d1407282cb17321724159824f0642058c0eac71f173906ce20d8a6b2f0e0b2c5cc418d881e2eca0c3cbb7082e2eec5db8bb916e6075457281b3177a061c5ce833104a22ed40738a6b0b2e02142068bb3264e1cdc39987450fda06343c18d9a84a310640d98bbd03aa2b940b58b9d0662061c5358597010a06343a385b7264e09ea0eac47f106a2dcc20b8bb908f207545de88d7071e1b345ce8161026e005c1d889c704760a34872423d97760cdc2ef8d6b0dc6273a08cc6f9047a217c08c867110ea1b8ca12423d8df22134439875c83ab06cc5dd840d176616fc5ce862b026e368c989925e83672dcc09b81b30387039c53541b38df216740e1885310961cec423840d17660394a1a8ae508fe005c1db81b324bd070ea55827a816f2dcc048847726da07dc5dd80b705962e64130855517520cb4128910e816f024423b81c3073e02da0e1cbb903ee2eec5b9807d0aaa2ea40e1832d17320c3c128877d04fd070e0e18bb903ee2eec5b9800114d601f419681d506a62eda0fbc3830f6507561ad8bb916e600045358907121601f40ba844d081a11e444f8bb3177635ac32285bf0dfa26e46a381d503ee213442981370efe1ec43f9827f05020c446cd8cc50e0a094c11e860d0af254ea0e1c00114d60244049802501ba03943fd8bb303860e3455e427b881a2eca0e5c0470c92044446c413582b622fa059c1350bfa161448e92ab0b66161405985b5042a072c1a8955f00260b4415c933f0d8a129c49f845b025220143b688be803300640d28213288622149a984f912ca153c2a993cd0d1220f44c1899d0a8a12da00cc06f033e0664000802504f600641a78a0284f7066403784cd04f6140412e427b80de011c0cf8001004a09ec15d802c84f7011c94b424d869e13820ddc37d255d047e40f88250f7216dca68833e8153315c60e8329181d0296bee86152c65025e2c08312806317fc05480170bfa09ec0dd80a90836035c0e682452ace16641d5804525de029404b90d9049a4cb428f87bf014e060c1e4835f0062550447a95831ac242049a587952152047a13dc0a90bea465a0ddc1bb01530e9c20d80a90b320164441841b015201642ff8599049a00c4165914f04c1093620d85990d16021c054805884931a14495865b145909061cf8978846f17dc10b4235a03211148784035806a5c9a0edc7fd0b51062e17d8686825f07cc3848023041204ca087c6ff010a0cdc1c040ef97fe0b4200ec0e714f2078c57a8221003a302c165857b17e22f6c07180ef180a1724a07873325be0ac4142834f180103be00e8413181500765ed8355181e039c53c81e315ea08840628815081a3012006c01d0c2e515412080ef287620f4517800d06aa043c2669637002a04bc0d28880821f007400b400d822e0eec0878411001a38b410a40ef803a0fe45178637003a1b0c30b82370a82062c74c401d81ce185cb1b812f003a008c00a86cd06a246f40ed86cb048208d41aa8a2f28aa04cc89b820910de03bc18b82bb080e1d8a077d4e106a21b2c3618555061a03bc4f541db945e0d44aef83b52ed503be457865b01de076a120c61706a20bac00a9276846b0d4430b83552aa20baa119c3a104c1082615b8290840f0c5c2a98263003a1c92102c739276d0806006913483f70aac00f882e83e70ae4b5d41dd8332066c00b4003800614ea02fc00300bd075600192a48313000ca6d418180061d6a0bec0030e2d05260018750827f1b3470c4125886e539c21a40ef858a13d2069c8c904c5))))) (q (q (q (ReplayFast.packedGroup 6 0x9d4708409d91ea0c5c04e436b85e60bfc8064361915622ea137c00306c209d4137900886c34074133902886bf003c00582f105290c3e13a95150e390b361668065061e3e820d5c057147e0b2c9da931b03550d162c8816c8383000401281c10126291c1a6430993662a82167c2cf042d0b4e1158a99018e29ca167c22b018e2a22164c459190d03e661a8bed01f2313c1848bfb0596314c1678c5705922a14062834516fa078c583822105a50d1616780f9189e0c245fd82cb05922a146298bed018a315c10e82d3902a0b4a167c0f9189e0c245fd82c90596314c5f6835516fa30d4063859f01ae0b3c34f84ab11ae3ffc206846f0c4e4e52167c0f9189e30d41848bfb0596314c1648a8506aa2fb42cf8b7d18960b4c2df80e5059e1b4c4c7430981f2313c184841915090c2607c8c4f25ce105c62942d3881a30f207ccbed05a603e462b8b7d068a314c20d8a85029b0c24a4081ff029a20821a2c0f918ae0b4c5be82d717d903e65f680f918a60b4c5be80e713a10ceeb1792db088d03e620d8a85186a2fb41698b7d114a1e743de82cb17f6038c07c8351184d0b4e61a8bed069e0d546138c570d2a1bec2d194d510ee1f6c1428a85000209645834285844a4fba085cf0d0216134a058c2d316960a145a880b1169a2c44073945114a90b5e10f859d129a1b7caea42d388322954058840d050a2d445a682d301022d242df80e528b62c42169c28516a20b4c3188b2885a710345a48285162202c45a68b510df21674a55884b050a2d440588b4d108e0dac34a834f16850a8e040815b06890a16588835501020a1406080e714a90a161aa835116522c4457d80b1169a0a1416480d7054650fc0b0931b276a49d441d8015057a24cc38488b31b96548a151c08116522bec11d82d702b63dd2142c56b0163106c52a8b2905a60d441aa8b4301022c4406082cb16422bec0718285047602c43c682a285a70b4c20b8b4a85a72d441af834f16222d0c34a841b14aa089459494c50c4618ac5a7833b05a60b5459c82cb0e450cee20d8a55044a1bec26c881f0f720cec142863a86bf2d440408b112902208496c86fb08362954060978d06b707fc40b434b88f60da21a2c2d700050d0e36b8c02867f044406b432385fe0bf480f431da7b60c4e9bf865f2bd90a6e7ff829b22b10c464dd83e0861f0bcc7c742f98c6e1762176c6eb13320bb418f42f7ada2257a16cc6570d110b162e885cd0b9e3374b6a40b1a5be1ee407c407180e202c2158c5d10b9e592a144c5fd083a0ed41b4428785120ac4143829b22890a1e14382b1218d0ace17c91ac850f4e8c14342b1a56a0a1a144c2870bfa4aac7e6428793d60a1ca1f80fc850f0a241438a0a855f4ed44f5428993d611149da8926850f015c4f542818dee595c35b427f8b361be431582812a36179436e827e850318ac37186df2c4a2cb213fd3130d6909ee2fe80ce84a7185c006864084a30004472424385fa19b4a89420b8416283211ed4430516376a0e0c09101260702115c0c30a1d085e04089b1026d07f6b41815b0005070e31e9667001d01c603297d28043182c7a383ab257e470c10b91a500e2182c7a381c31e0e4314021811705a20aac15a9143004207f4022856f045646ca0fed2bf00e2182c7a381c31e0e045c10b82d1056a450c15591c3234a431429080431f9607f4bcd42178bfa182c7a381c300de17fc28f823d008a106c2078417042d08f60e1860b1e8e01bc0388f070bfe147c8e1841b0bbe46948628043081e105c10b81090ade00848a091b307ca13f210bc0710c163d1c78389e903fa28620e1c70d218a182c7a383b7063a4afc8e183ab234a229c0e18fca83fb182c7a383ab2d11070e08a8448837f1cbc78841b38a16019441941b183c208520c0c625211d01060218938807f010401f8f12819b1d34971875881671d4c390901f053640d2004c30103160022051c1110879027610b83450e1101a614e824280cf03940c0406585fa2122027c9a1037e27ca025c0e3020e4f44a6940378fae1f02014c0a32aa900261d391c48007000c0d9904a8007000c82c90552556000c2fe9058800741540018b1f1ef5000e0ea905707d600f405d85190b260dc41b08dab00123a2c01b87c50f9a1f24007929924da1cc43b892e909c6403c0148633205e249c11685750136225414483f52a320abc10e8002805301f40e140099dfe002498d80b280133bfc08b81d507d600f428c8593013a1e1c3e287c925324ba40048029205e18cc0254009807a075482b8eff073e41343c387cd0e621f1494f92990a7a0fac28c8dab201e5c4c03481fd03620e1c004806500ce57dc066821d020e1ccc0be81af2af2013a0d8d04f07e6404c81797591d0d027677f809d073e413204ec09d07d600f428c87872bee1f143e692a10e620f44ab8958703620fdca2b41d5876e069a0e1d02300b203ecb0d40b3a01e0a84059905880534bec0148e8680a302b402892cc831b0ed4a2140b3853602cc817404b873e41341d5904b263641648119057201e01a41f5804a809f17048174037a87e403c03e904b04ee00dc81785c100b2201482c88a7009706347bd4037a87e403c03e803720b2005ca79867d0bfa270201bc03700964fe4027418d963e415207dc2ab0ad5012e28c8377031a003c025904b07d60f947bd904f20aa) (ReplayFast.packedGroup 6 0x52aa172c15b2ab2000a170c03b03410b7e01d927285a3044c04b800e83871abc0e142cf953a0cac52742c78baa04844f142b1ae760a844f6428182b624340014271881e257a107c33500410226138808883ef14ccae641e9839217f40fb81c903d200c40e441e986aa083c16581dd069e08bc55583a7076a016403587c303d228f2117cbe917b62fbcbc48bde841f0d3c165822f0b4e19644fe41f7882e07220d4c1a91015007600e8c028393083c0fb8b05039230640b48c0b064e5ab462680e7150608840a589cd01f2000c9d6888683930a040e4865b08f6289c48841c9850207245bd820f181618c40fb8b0502961abc0738a83044203e46a0863d0dee5ae40078c4302fe19940f581b1014a4ed416197fa850331345f581f7160a083c605825910424b640738a832f120a04612834f16f50a06060965a841f31541aa8b7b039231340738a8306a2309429f96e683ef07dc5bd835518aa07dc5bd81e3189a039c541834f184a1a5444d809901f107de60580e7150608740e48c4d09a620942db882125b2053c96e8bea839307340738a830a7e0874605814f032e1d542db80e715061034a198c3a816f02140e48145016d076e0d793e283530b94158899280db137420b81e3034a0a2c0d48001004a07dc04981db017207cc036899d06ad01b60d281a90516105c0fb800103b6009404980b903e6603403683ab09ba078c3fd86eb12d237f425c86cd204d07de26e841705360da4145980d0352510c1d5856b081a0edc8098f3b1c0e2ddc1ed88d7091e0b7c6b09517091205c20edc001004a024c2b58951017100b62408017012629fc2408017079202440ed8025265a465c34586f111960b1c011820f05161e7c321834d03ee513c165838f005907de17c835683b74f3428f402d812600942408091005a03d420e40998076026200fc2ab003e150c16341d9870a537a0d6c04706c256f20d1c07f054229420afc15f263643f20afc15f076e493a0afd1d10aae09d41da82b50d1603e20aac477087104b633d827504e63bda052c0a5039a04b458c8beb18d60cc40fe40a5826e0cbc635812d16320b840968b19026e055464f8c6b02960294649957f193218c423d84190fe22a5c64b82210d2610845f580850ffd05560aa812d16320cd46354155826e0d5465080a51926192c1a78c6b18f618ac34a8280825b04b409b81e319320d3c1aa8c6b18f65e24650412d80022a5c642815f193204b40aa8ca082bf000454b81cd059e08742068c9101ca041439a92d9032e053c635412d80022a5c10e8c9909a6208496c81db18d502960528b1902be00ec09683fb07265cc20afc12d014a2c640ba81ad193211cc1d581a2825b029458c81ad193211e40528b19035a32646358c9f0c5a11cc26e81e305364b544699321076e1334023800b09a2057c177812d2f0506b60ec8137014a2c640d681f7193d06b60d680a5163231ac0008a97044a609441092d903b74c74b5541d986aa06b665081d9026e029458c8001152e113463586fb044a1364410884725b2208c40187e902aa053c3189677035a4634bff868f0d222004219851903b507660528b190076000454b822502ea068403e930d104a16dc08380dd098e31ecbc48c6a814b039c54b82d1193e029464c82232b4220942db8beb066e0762197c35519410b463d983b708ea005a052c2d108de10343f88c91190a325c1df832f0cb2378c1b5839d0d060294a1f8beb24ba0e7c1af8422873b0b441aa8ca1065e31ac318846f0fe2103432c8de3192e321464883bf073a0edc0528beb06be3d7a1b5c46f2d4a0e7475f432f85a211bc3f88c97190a103464883bf08322a5c1aa8ca1193e18a41978c730cca378c31e9220865f18a437b8221065e02145f5432f865e25ea1afc08508322a5a187c2bd09e90b461688c6a86130cbc33342d185a20b861988bea85a3060c0fe42cf845603046424217842e0b3c1844295852a0d7c17e836a859334e4164429ba636005a126c0970165089e1138232840314541874101810a04020eec057263622dc02c41c5866a03e2078c13717d2087c0738a77036a03c4b27810503fe038c43f8bd90e020b2c5f541558df60b84a4841538c8e080c1a940f1829e2f6a06cc001041a14dc9b0409f9dea25647b6403b869e00ea046c065059a01fc179809e807707bc1d081dd02a605540f0821501e21cfc01d93b503d601ae0e2829b053a0a847da403b82a607740aa81e1042a03c41aa824d076251bc0f581ef0e7e000401280f307424ed403582d101b21bbc32c82010c323f348a291b12392431c88891bb22ce15d404d851b0076183c04642d18c7a10948e540d982a607740aa81e1042a03c400088a305a101ae0a981dd02aa078410a80f1049a0ec400082d10dea228c000815302aa07740f0821501e20b4412683b10dea07dc0f783a1276a009437586ef0c3238740358831255215a422f80d880d74ed40358431061603621d8d47527b509360f0891f049a28f21d0c15302aa07740f0821501e200046d9431386260c82160c79b24950ad68bb8020841323149a1954282230ad416040b58b0e02d2057c11126e5010e0578208806b010c01a438b8a524dda04ac21301290ac620d82b0846308c435e438780ca28521c2c1730a010e0e4be8968870304444db436f8426163a03ace8f00ea)) (q (ReplayFast.packedGroup 6 0x1061e7803f082e09ec1c9847907c6157c23e83690536036c00b83b709bd00fe1c9832d07c500d60208035007d009601287ba81cf039c09f402f81ce00ba1fbc0e707ed0d860738360858f039c16342cf81ce0b3a140c0e7050100b6073802c85ef039c17b42d381ce0b4a272c0e72029085e073821681df039c077437381ce0dca0bcc0e702f106d607381b4871300941c443c381ce0f0a271c0e70fb91056012841489c3039c49744d181ce17520a0c0e7028103ce01280f2899b039c4af44c781ce5542262c0e711e1048607381208987039c2cc430d81ce0c32260c0e7266512fe0738d588973039c4c344b3804a1a8a254c0e713bd129e073890c894b039cab3449d804a21b224dc02510b102e601280b88933039cac4449781ce297224ac0e7153d124e0738aac8923039c553448d81ce293a245c0e714ed12260738a78890f039c53d447f81ce298a23cc0e7153511ce0738a8888e3039c54a446d81ce2932235c0e71531119e0738a8a88cb039c55b446381ce2ae2230c0e7151911760738aba88af039c529445181ce2ad2224c0e7158d10f60738a568877039c530443781ce2b4a219c0e7159510c60738ad08847039c55f442181ce2aa220ec0e71501106e0738a4a8833039c550440b81ce299a201c0e714b50fe60738a5e87c7039c54343cf81ce2aca1c9c0e715b50e160738a7086db039c534434581ce292219ec0e714e50b860738a6e8527039c558429181ce2b5a145c0e7155d09ee0738ad884e3039c536422781ce29d20fec0e70839071e0738a8e8357039c56a41a981ce2b320d1c0e714b100960738024833b433413b91ce83130754785417b92960e4c1b6413180a60b7a08bc19d287e0b2c0ce80d70bfa106c1a8800d0d86045c0bd871502620e1469e82910312102c0104189882e120a098c2cb033a003408b89a506a21c54361817b082e0d5400b941900b2089c27a8233038e004431f848325e635ba08bc5fd033a07540d186110dde0d5416585910d860d4436680d7022e25d4521840f0312290c098418993fa2aac0fe8b0f07c504c600b841b004a17f409880910126240422f83cf142d045e20781a3033a17842fe80d706aa0b2c1a886cd0d3a0a4c0c481750b22184431f853100b2106c0d48117034906a61aa82cb033a068c2fe80d706a21b3434e8293031211dc2f041a3833a1b0c11b419d8bfe067203fc07f034612320cec1a9035606741aa82cb068a06a41a883b52ed607d697984e104c106ae1da83a700b106a61aa82cb0352005c023841b04e106a60ce868b0bfa0d4420183550356035c20d944303520a5410b8fcb15561bd20cec2cb0e36067420b81f50906092438941f585960d540ce871b06a21c542c88712837336dc0fe419d8596075c2fe835101ae106c1aa801703ba356469e829103720a540ce41b98bee1c220cec1f515565a0a0c4c07913d607f209fcc310ace29f207bc0af002d035e20d8718814f00c4143865b059617dc6b9405f82e6008c170402f8d96160c06b802f0599013e51581908093155403c402b81360fac28c805f2bed008e20880a7009e00ec20d80250bfa03dc1a7809107f215b420784810a3e0a2c3cf944300921a2c99683ab0062264c011827b059600ec09f802b2a82404c555879517b504fe50f8a171bd2404c55540f7869e013c20d813f059607649dd84f9081e03da09fc2cb06aa029c0278417083601f43d1813f02e64dfc1d88133081e592a09fc0f90836301c47886ff24ca1bd2053c04f014e06740dc813f05960d541a781d90f460cf209fc04f0122106c053803b082e15b4207834f0902228c28f81a50d161914018813f05961e8c6158a7d186e2fcc6188c1f0916089498685c90312207a0dcc34f03510676027803b0319041e14a80d583225482053c04f0836009408380450b32035405381b9033a0082083c2cb2636013c2fe810713d60d3c27f841389020082083c417083601f462c8c83151e038c20d8a8f044a041c2db882506aa4c34644404f809e10461da8020809f4c6c2ff8355076a106c2ef82cb069e34f41c08291082207a475f804f0f4510462fe840b955636da1fcc477007602441fc440792e23f72202d0331f0e0a7c8474403859613fa0efc341025d045e023895e814709440ef80a2803f011c07c95bd022e465c28f8199005a0adc00f4231a88208c21ffc0c328650ff60a7870682a31a540a843fb825602721fcc28b08c10fde55489a701490f9e11d814f20310026004800287834dfcbfa83c0846b08d486943e39c6207f21d2c96f0749032e9b780cb0bd50f5e0ad834d00050f4698488511dd90f362cf850887972fa42ce8c50878f43d47cd83eb21a90f1629186a481d303a421d43bf83aa3afa1ddc1d50d110e861f494d8873b5bc47eb82a121c900de3e080370f950b7e16f95ce8513004493b42598136513474341d18de25e2a0dbc6312c9a09620abc74d078a160c0ab80e7036e17f40e885b314420d540da8fcc836f045c3a682890e9a0f142c183b5081e006c2d841158bfa04540db436d86da432a1c9c2fb05de411a096c12d18e90006000802501ea150c579438f946612da1b5c08517c10d867418bda85a3056c168435f8d623e421a6d6c1028e052c5d0434381620d0c198832b195d0cbe2df832e807f00fc808432f8dfa17b217cc89310a6) (q (ReplayFast.packedGroup 6 0x208c42f862d12c1018e20b80fb019200c42ef8017026e0e9c02c82c5046e1dac6f18f3b0d56055c03140fb81f6008c0b740fb877a032412780fb17c65d641658bd881f70b2c06480230bee050412792e1077a00c4086805f022e03ec0b184f5303a3cec014815702d1058e08685410b161f0c66e83de8283008c068410d84be09b412e41098076108a06bc3b50bfe36ba064c5ff022e17bc01885fd050e105c06480d7002e28042fe8031047e27fc2ef83a70736436447582090166100403540d78bde17f401880c9076a2aaa064c2cb03b9018e4b381c6806300c401180c8806300c40648245002e035c2fe85df074e17dc2ff8059081e105c12084c3094a0424165834f0466098412e89ad013a283458f83cf292a1024bb585f30a720a540b184a308d203fc20f8141021a22bc87086a10402018c4a7410d8bfa00a43ac810d0162300c25e8cc0821b2cdc2498085181d03ee58997591615018e86c83e9085e483c8e68063256249240868180813710440144069876a006a01ec301000500a6014871b1e7d00a60148f4d256a3d22014c03d276a0dc4014803d03d626ac00b40299e2200a47768f110312229a01ec371000600f40018f3f00d211147a740698b26069c03495d31e22026c0fc836681373cfc04d8f49010603ec00183e5088212947a1954b1e8903ee79f80830006468c0a781f1026d026e79f8f4f07da11140018f4906fe0082034c0591e7e0914785801700d226ac0f68f4880d3000c04d8069088200547a28f49299a558c257817081373d3c222800280d3000c010844508823d3c7a28f4906de05da01ec0691dda3cfc01e85190b2624c4222844100423d3c7a28f490c2a0ddc3e2929f2542026c22684551e821c1479180290c663c4204dc4352a5212142508f4280d33bb479f85190b2624c479780691e9e026c1e884411e8a18547a4829f0f9a1cc43b883f5029e45c4ab68f108137000c0348f4f1e5e3bb414f81a70b2624c49d98f11005213ec2f140699dda3cbc2c989311e92073c00180691e2200a404d805901f5073e2228f3e80d3188c28b83ec8053164c4988eed00d200a204dce8710ae4a6441f86310e5901a61278f3f007a14641bb87c50f9a4a64398806905423a1c33583f501c6073c10e8ed28053164c4988eed0422281479f82111e2200a4034c5c11e5d00a601e851901364bec0148069107e07340a7929900063a1c44e815b25e60aac19c81f504b9084679f803d0c663cbc14f8210838f320c64481c712c6171c63c4207813e09e40ab41fb89760c2a0bec0f30d1505be38d805882cb030c1ad96fe8293570c98786e3093d02f69db8821108e4b6440f87b910561bec1ac94d5298606bc9f28695260a02f435b860502ca05240be80e104b1059e158908b246a110c9264153822e0d54240802f0196059c1b08c69161a11cc09b81530149032e07980ca82cf0ecc0798355022e12040ad847511661a14446864502ce07ec0608b9f15c605bc5d041fb85020b3c24441678ad603cc1d38b1f02ce0e0c07a81fc82df120409084d3104620340ad80f302d6113c20f9563042e0e9c0b340f381e6005c4ba81170c6e18d40fd856a81e70ed427381d5022e18dc31a86cd14861a2432d82d926a64cb427294e3003600341aa866907aa03cc0ad83ab0f2a545c22f92512472081a079c0930d9a20d431b868905b2127432d9353073e07f40b780f307b200920b7c09102de00042b543d5893a266caa09767097e0f5441a81fc89cb006c31b849d06aa011489084e51391139e0ea919686bb0304380835c876305cc1d841dd83ba15aa1ffc21d07fd06de0a581b689c71bec93244df86aa513a0afc15f1ee50b1e0c182c686970d2c01744498036487a211c9f100b1105645e829485db04ac408410b843e042a014c29f0051090e37682ec837f09d4121415982b206fa204c1170ac90f3e27195628733087c10e8470840b0814636436b814a2ec4060846484b70af404e413584b600bc00d83a70bfa136c511846f08fa1b141aa86271206266c09a43699fb611148024207a1a638543f740d3a6a64c8c06940ef8e820272017c01b076a006c1d98f930d9617f42b5801b005e11d424083a71f260da449f86eb0bfa189c1aa86cf02b622fc1c180f511e500be7c9835527463e4c1b4893f06a200bc1698217036a0ccc7858207037e18b40ce402f9f2617f42b58369127e224400d812d11be0e6c0fe92af01de081c0178c0317b6300460495e116dd0da62fe83c30ad5006e2fe85b304b617f46ae801b0f9e10541b4836b06aa558c1cc8217079e03fa1ccc5fd04b64aac1cc90010b723f3417f95b31f090f3e4d48fca87330dac2fe801b0f9e096c6ae841506d24aac16991bf2d7a48f21b5c5fd04b6006c3e78d5d082a1aa41b4c7790d150b4e1698081190e0304211435d86b621fa16ac15b094e070a0a4c35d01c605220b4c0b106d6071a09fc4092da901062cd888f26261dca01fc13f0082219c1e7803f072606ac37f864d0ce618b4249413f808221541c9841704f604fc2af83e2827f105c13d832f081a1122020c04103561edc1e7803f072605a421d8493004211dc0d4862d28c2181c09f8865044e1f6cc124169872601040d583cf07320f8a020c3cf007e0e4c02087b7087658ac09f822702d210ec3a58a34827f0d3c24982d508b9) (ReplayFast.packedGroup 6 0x1a6424a40d98142088c112848d036a102c1aa834f092612542ce848905ba21d44278773013203fa050c175020a036460480a1303a2cc401d818d2ed503660828c6902ee036466f859d0df205d42488ba1059208749179413102a335c6538cc92bb203d46048215014260740b98b30820b31a40bb80d919be05d42488c0902fe04140628cc0820b0414081417f9812124403e8085002e120459841058b3a1cd439d878f10a60aa413a8cd481b331a4248835517420b2410e8889035e03640a9801700fa4f2206cc351111231a4604849102ea0d545d0821d059205dc01780ff014260742af8b311162041408180dd00fa186c46e976b236e044406c93b5076627fa0bac41102ea0084001802902ee1244604808516625dac2658477196203fc66886fd0abe5dfc432885b101e1ebc28394bf0886110412781890ef6091a0bac411005212440ba8b31010a30220bac177082603fc37e803b082200bcb908cd10c9630242af8021033619dc431884f065e21ac6648ca701ea230412b8cc103aa5b9209ac2ab00c5033e13d81c30281020e041847b0535033637583ba8107020c23d83bf110e2c7c1a58049002e01b438d83b7082212fc9969197068623d41ca80cf02e205ec00e821715ea16047c44083910e07bc23d83bf00920bb400b806306ae06b40168349038101ce1298e0880ab0234143404b842601cc190404986a2012426d817f026a12ac041839f00965d9412883ab081a01541aa867f07ba11241864083819a012202ac049256a012409a808309b612ac36386cd276a01541ce95b726ba508c0bf81750b5a2aaa0bfc049026a136c4614055809204d49d68049026a0eac1aa84db00aa19fc24d413583aa01243668077019b136c00b4049809202fe2068134809320d40244079a6fe4f6c006936e80930b6c0eb804901e602fc11a404983ae01e411a817f019a012203cc17f019a003402483550d3a558c206807928f60c6caa0820d25020f6c43788ae82ff0d5415195630e36055a066c0cb106a10340bf8355019a1b0c03c8989051208c2066c83506aa056c065840d02fe0dec03c84110546000c066809707520e9c125417f837205cc0bf8355061e1b4430e815b05690c3e0dc8319041a1b0c1878762837306e418f800d0da20dec1218621056b22fc1d3898283731bbc9b7865b106a06e2118d44105461d6495d815683730d541a88111046206e4ab1806a84bf097c5f042358da2187445f408b8c7a599c9264077875601dc1da931b046901de20883b500360d6c15a83ab0316363c13a866d23ea229c91c808b204e255c1f2807724410d6e20883b503161a2c07f43398abe1da2195c669138a0cdc1dc43238dfa582217bc0fb065607b2172c3f906560a4a16cce8725824c22167c0d7018205b20a4c0a516362c5c2af822502910b2e21d859d04210b264eb84908433086434b88648433489410c8c14858b0d5407c81c90652023c2628b710ca22f72011c02306d50ac601183f68523008c17241c980460722145c0230591029601180a48503008c2a8427b80465562136c02308b10986011874e84bf008c1b9425d80460e2a0f3c02303cd0266011809884b3008c2704171804605c2124c0230b1108de0118d408467008c98042118046125a105c0231745082601184648403008c65d41fd80462ec20fdc023168d07e60118b2483eb008c5ab41ed80462d9a0f5c0231a4d07a60118bcc83bb008c5b041cf804610ca0e3c023086106d60118420834f008c1c241a580462cca0c0c02319a505de0118cda82df008c575416d80460a420b4c0230515058e011827a8283008c671412d80462f1208bc023175504360118b5e8213008c69740fb804633da073c02317a9035e0118bd281a3008c66140c980462da205cc0231a29029e0118cfc80c7008c2b5405f81ca50d2015c29f0055016601181fc809756dc9ae865d2d9100c60c5832321f9008e16581dd00b200c4011804b0bfe0b2c08b840f082e018a018c2cb022e008c025816f00620d3c088816d00be22bc014828702d1016608b840f082e008c025816f006217f42ef856d002e1204165824900b250fc031834f022207a45008da080c707ec0da80e680b3008c014804b02de005c240803102d2029c4f082868097012c01885fd00b23f241d38023002d0166025802300c602e413c871b00b2155c01885fd019215f433680f905960922064c04b00461c6c00b80310bfa21bc02c841701921204105810911a103260648669022e18f2064c04b00c602e413c871b006217f443784170bbe03e407981e9097502e6025871b006217f42ff83a080c7012c2fe803100461c6c25840238192018c20888af01920b2c08b8023287a1704068402381260b2c20783b50046012c01880b9099a0692031c0c901ae0b2c1db83b50d12018c08b80d1876a0edc1d58023082e177c25d8a288193045c1d58023082e012c01885fd1c15012e207804a80c7154c9dd404b80961044031404b80c60ed403e84170bfe03ec4fc80c9077a04dc08b82cb0732012c85482c5277633842a985448097122c5f1804b17b1018e0688059058a018c07d80c9002e045c165810d02c633846db976b2bb20bdc49b406380c604b432d871b00b20b2c086412d8bfe018c32280fb13f2032420b8031026e0e64078812d02f2085c16986ff09b2)))) (q (q (ReplayFast.packedGroup 6 0x5c03193b5048e24cc93a89f909de22ccbb5801302360f841b18482809b013415680bf011b02b403182bd0576001c4f5801d013a023205fc2ad015a27ac03f80b305fe0072056c0bf005d013605684a5259a4fcc026801d013a0a5206fc28b0abe05c2067c0c9048a0d546d480b103e2007406792f501be0bc417d90bc81bf410c177901a819f18f433e914f03e200741d3934b05f60bbc82195dd29ee012c09940c9848a07c400e83a71b5202c414a92f5117d031e15d806281630d3cab1408b805a018a020cb9b17a23a8c07340058162001404580c906aa05bc00280a5018601040ee808b019203141a896e703f5022e06180050082077411280a5018a4c3427185a3291e208403e80dd01c603943f381f903ea0fbc2ed83bd04b2005a020c005014a0124064808303da1bdc020816f0c5209ec2f34041800a020c0f680a5009203242d180c3018a022c08686930c521acc43b87eb081a58b40fa4005800a033c06180410456558c063802f069a056c7c440d18df22294429887719b1031e00280c701a20104061808315da038445288772cce497a068c0df162d031e06380cf800a166c2cf8b1700922c72063c0c3008208acab18005018e00bc0688b02818f01247c980c3008208acab188991ffd010607a80cf0b3e030c0628041018e0124584877310aa1e4cbba801c818f00142d0804181ea033c2cf80050082022c58187731096211c1a791d71689022e3578f930cd212b4357808a808303d4067859f0082031c349811f0c521acc43a884f0ee62bf2063c04101ea1bf4067859f16a6031ca554041800a01042068b5c808303d4002840d00822c0a07ac0cf000a03d408280fe823f1be42cf82f881ff03e437c859f0186031407f4105800a033c07a86f90b3e030c0628083160603fe00e823b05521e4443a966481eb038404185a081c32dac0248b62819f001458b80cf01bf020c58d40cf800a2c5c0248b1d0cd22bc42af801d1b6e09fa002c0c3000a031411280cf163a59bc36f96da800b018c267805901ea167c002838d255e0ef406193b710421f9c1f7400581ea001406f80cf16b5037ea2880c2800b030c0028809103e4eda002c0c301ea167ca1882250e024edc1e69265102e233c410820301be038400286e30b7a16ec3c787e702ea0fc41f78513020a0ef40dd845281eb030c11288d5019e2c742cd930d0e1e208c4108b0b101a1f9c1f883ef077a03d41f992af06fa0e3458a948f074a59bc10180df01c2147437185bd0b76114c3958005020903d60618225019e2c749868825109e166c38094ab1625033e1aa80c30456033c2cf8137088e208496c81372d06065a067c4cf0186558c1158059005e0a6406781371616111c1e180f510421f9c1f883ef06e20ef412c921e819f030c32884cf00b2030c14c8ae1119a0fcc1128701276e0f3493288cf102e208c41086e30b7a16ec10180df01c2001440687e707e20fbc28983bd020a4abc1be838d08a62b9a063c84b108e5972061c0cf0092030c1a280b12ac611b41658f93018e084404183f9083603460ea855f2005033e017846d01860d1410884a702b602c4ab195aa81870d5421d80c30806033c4109680819f211c1aa843b003a030c201834f08ae1a546a540c38106012431e801d08760fe431582111f2602c42cd924d095a068c3fa840d087902f619981c88073020c024863d05a1007601c808301fe02f402480c3003a10340678ba7198e33341ff873b10a6351c60740cf8186033c2cd80390106599c0248f93003a18f410b9563200d033e01c840d003a030c05e8081197e03942df945b18c5007601c81e30186020c07f80491f261034130801d166e18a40588b2b0fea022c2568b2e803b00e40248261081a3e4c06180830c7a03fc05e801d010a15240af86291999030e01c808300920504b33863d0186136c00d8261248d030e05e80390186078c0d28221010601240a0966701fe1bdc26e8237039202148d0846f0301030e01c80830092033c41a820b017a047c06180d0823f00e458f84db010601240a096670c7a3fea06cc64b2d1d02f601c808301fe06d4244855f0072012424986f908e602f42ce8cd5091a212c42386b90dba1b7c29a40bd8072078c0248493036a11cc2ce847d0036085cab18ff88143028409d938681434edc41092d9044a02f40a1938e80730364050817f08e64edc410884702ca04dc3808355069e31bc630869523ae535444d859501fe026406c8bdb014205fc23993b7104a16dc4118745044a06e40b28b0d06c250d4081811f0406279401c818e83730364239817f01421c0411293b7281603645ed4165814205fc38080d908e60594631418d8c9a0cb42af89ce82ff0364052410586ca04141e98d530fc210ac3af4175845208b415341058852109c9e040d98142036408282d702ea1944249417582ea10641a88175092a041406c833b014105d605081050ca20362067c15b019d041606c81cd056206d4050814d199e05040d783510401036605080d904160d540a081b5069e080434a828501a1036608280d908160d5424940d9820a05d41aa8c0f020a05d41aa80a10e02331c06280d924ce2cda06cc355020a331c06c80a1013203fc0bbc55f079905d6050802f042e558c040859f1fa22dbc82882790e550416050945101b202842ce840b069e) (q (ReplayFast.packedGroup 6 0x133c013822717ae010411280e116fe284c5e44043804e010c029945106da0cf434a86290a05014e2ce821f0ca21ddc8c6862908c5010e02194811042211c0a6816d02a20822021c1fd01ae069c34a889a80470044013812100c60384021930d0df6208496c884700a607240028023034e04b402f960880a7167416e97a108a219445d7404380a61c040218b7f044e2bbc1328bc880a7039c0b180a701825b9a020c041044d010e38093790ca2001441085d708b9008eb2d8147271e008a008c05300de023c0088109038e072424080c1000a051c080401180a601bc04780cf076a019c021859d07660042067c21d09a2120421b4043811e014c0378063004e010c0678351003a038406880d9086e33ec69181af01ca0ff206cc4810009034606084c10902030a067cb65090234ca021c08f00a601bc0138043030610dc0d5815306620f5a033c08f00a601bc031803701f2107462084b9016e12040608c51160605ac1a880e1184630e41ac81af00cd023e029806f011e033c05b81c8819f023c029806f006e0074199862b019e16742af8118819f07ac0e3814f01b20304ab08196811f014c037808f038e0724060801d04760ccc0a7862d060e5bac3d5408f811e014c00e855f04760ccc0a7862d085a19d2047c0cf0cd2014c037803700160ed420e8c411606314425c80c10c9600740a7862d011e49c4432875703a606bc1a88c22811f0e4404740cf8cd2014c03780372b1502de2ce841d01a230c2037c037004e11f403780cf016e038c01c859d0abe0cdc314811881c71bdc10d81c9028e18a419b809b2a6202140e740b7819e01bc02480e30392058c19b80b681c7033c037847d009200dc01380390dfa086c2af8337028e54bc02181a8819f11f4002406f88fa0014041847d0092009c03782d5072501be041804301f1014e037805308fa009c1da8049007200a402f80cf15de0214113405f800a02140d3405388fa020c024802700a6038c056800b076a03e402f80d681c7009c075803880df018c01b8027076a2de45e5806f15d212045e780e301d70ccc00e40e3804e07a42af86fd2efe218c42780cf17a20d44070832f1785033e2ce81d5002101be01382e103d200dc5e58b79076a02149458bcf0136009c0f48b79015a002c198815317a2017e2ce801102c23c7201bc02708ea11dc2378037000a017c1708b7900de02de042809a80bf009c23a8477006e001402f80d7034e1bfc04080c524ce072202fc02708ea11bc01b8477000a0b1c02f833d08fe05dc040405f804e11d4237803708ee001402f838d07e602b400593b71d4620942db80812ac60ecc062859f1fc23eac80191910205017e163805f0392035c096887d034d017e02f8b75178e043c138405fa61e20942db88230f525e8402f80f908fe530415085050039017e98788250b6e284c02f833c806f11dc002846f08ee134423a8027006e033c05b814709aa208c3a2830901c60d7425485aa81c707240c98168816f03e405b82f7059e042a067c00b0aa902de07c8701028e4de4411874506ba0b943338292808702dc00e403788de11dc01b802707ad00de237847708ea002c2aa832b19ea2712013c34f004e26440f9812f003a0d5401b858d020e009c0058063006e0a3c35284ef09ee0d3c4c8804303e604bc99f801d007607bc0f081b1000e5264259845b0252137c0d94037869e009c4c88297006e00ec0ae4037825e00741aa800b052a19bc4fa932108ea19f4bfa83c4804f00741a78027006e033c9da824724ea13c400a82eb01ab02ac14340cf806e007401380ad13d601fc17f80b303de01aa055c0ad013a003c1798f79205a0a7c823403780c607540138355015a002c15583b5287e062411f803713fe586c9368837073618f447586690e3653ac1d7402786aa02b40588063048a033c0f880c9004e0ae405586bb01aa0a5a070c00b15e64cfc4df40d3815a411c80682a11ef102d609383870329027617f86da811b01ec9768992806300c4865803d23a1013e345919703a10046056800b1e561322005c09d0092288c04e800b0106013c05a8049002202341cb88e6811b0e9c005c0170b8202d4311800b009e0edc0468076817f0124041863c816b027402485c11f26002c04e804f00fe2aac026c04904a9002e9d193b500c618cc027943f00a2013407e800b001e0bc400e404d80ae0274027808304ba50fc9da8633016a1014222804c816b0274027829b010618cc143866d01f211f4c0e8004813b09040088059255e018a027c245009e02c408888912ac62c7c0678026810f0a7417782fb2059013e043804f03aa4b1c6d48063002e147c15e804507461bc424c944301a62ddc2768638810f53fc027c24500c636a415d804f00f70a5400e406f95d20cdc5e74053ac8e2dfa028c2bb009f04cc12d404d8ec20da2012c06f2bf623e40124011809a004402787892ac5013e008943f009a02b4156932100d501360ea804d002e01bc28f404d809a020c00880f300c60aec15e80ad055a19f402780b5042a0dbc035956300a236a406780ea809b50fc008c04d02c20134008927480270074c0e81c480230134029801100c60af498d808700265dac4994013809a018c03d809d017e012400a801300c60ab4123825b06ae13bc18840bfa636005c2418933023627e204ec04d2636) (ReplayFast.packedGroup 6 0x26c17d82ef076a006c11c818b0066510c11e86f502f6034c2758086803f0ed4013866903aa00e40198091003e018a01cc1d5076a1a2c0be80cd006602640318357047a070201bc2390daa2572019c013004f0074019807d076a026c13a82ef05f6009c0c581d5047a4112013c02700660eac00e807d013609d413382ef012600dc16f82ef03aa442201bc0690e8217041db83fb03b244ec8bc8fbf23360aac16c4033835a007403e803305f6026a019c01d097e01f411c809b04ea0bbc0ea826f01de4112013c381076a011419f80a31c4a078ca218063030a1ab402c4013807200140138be90022004c03380f8802700e40138be90022072401b83cb00662de400986f9000a075400e8ebf0c62052c60b81e5069e308c4e983030f5a1ad2013c013000a009c245801d06f20722013c013006600e401b8027026e0d3c1174027a8a20722009c03700662dfc0028bef003a009c00b83b70822004c1938ebf183900ce01b803300720f8c0168bee806700e4019841d03920b5c2454033807200140e4802d17d22494494803303924edc41088471046200c3d48745003a15c40a2806a8073020c01b80050072004c3c481131f2605c48e8403786aa012401b80f1002207540be4037812e056c0028013000500b603880c100164c6c016857700dd00b603e80c102061cec429802d006e0734ab1931b001600bc11985e91f563e7c135807280df0edc0374073816e3142037c749039100b603e80370182087408185b7104a079c01b81cd00de018c049802d148e0d5a037c1d500fa030498d800b039a02bc3a4872b039100de03780c1039a01c41a88037003a4c6c6d48047059a077ca3780412bb501c6008801680df50fc00880c100de1b347fa406f8022073407b8011002e007407980110396510c20883e7058901ae31881b713020afc6a5844b0d1e4c2445387c5060a1e841714041803a002c9bf817307620c4c00681a1098e4c6c0204067841e0072030c0210086000a02fc1570f15013604293dd2869010e9da804d08fa0e9c01d867f005e12042b0819f03060074021812b02aa017c0308067264201ac03785471f9101be293813f126d01ae1a8870880cf00440ab83c707660e6c17e800d05810186026803b002211f4021815500be0e9c01784810ac200744fa842509762be42dc405f8022013423e803b026e120409c8c8300be0a0425d8d4f2ffe531c6404043809a004423e83a7005e00ec09b84810ac2067c0c1801d02720ecc1cd8061016a0b340ac82d302f218b49c48043058206bc1f584bb06a231e2030c04d08fa067c2b08011074e0e6c1d9802f007604dc2408183003a04e44fa805f2642055c04f8af7078e0bbc445918080bf320c1a8828113b231e202dc0291fa647448d690cd033a1d92026c15b069e056c1aa8011009a109431e83b507664ed46db803f00520674117404d82b60d5400883b5076611ec1a793ad009a22cc9d9830b045d015658b847106620214014404da75a11ec00883b507664ed40ad834f28de0d54a8f801d00e2453c1318f0b045d010e87e924f11164842004c18b001100fe029847b08fa0ed400883b309b60e9c02680491f2600fc57b809f014a081c06f8043023a03e2029c47b009218f40649562808711e458e808517dd00fe206825e806f0edc03b4033835e1be426b80a080471534903844123b1004601b803f0306008c0588011099e009c1a8809b003a27d40218287068210540b08057006612ec0ab403380060acc2798033015a002c20387cd0e52014c88b80610111014e00184450565010e0118037016202b402181df055d00de00884cf004e008c1a884bb004600fc1a889f5003a02c401b83b500a65dac9768055013a003c179904280ab00740ef82e9008213c402b807280a7008c05880ad0086077c098806a8087008c01f835113ea120401b800b26fe010c49b80530586251c9cd4053803a4ed402a4043803a06f41a38054807f00dc00884cf007e120a020c0ad00fe02cc17f89ea807f008c0588011099e00dc01380ad00160ed41a8815b007e01041a081f714120932020c02306a2009c01b8011099e02c401f867d015a002c1e083c5137612dca1f806a807f056c00e803f052a058402b8685111a195425d88bf1286259414680ab056e016a01fc15b015a10e41c788bf00ae059a011c011099e00dc01380ad00460104021803f02a6032c0ad956300a60eb402b88b3111a202c03d405382b602b40298439052a264409280ab091e3f2415140539d1e062c7088161132222cc17380aa807f010401f40438082008c00884cf006e03cc241404180461204021801d002201043808037015a002c1da86cd00f250fc31184cf0016062407c82c50431010e2408037076a010c029976b0119014e00e8027001619fc0cd831328de1e6402a4043a76a264400e83b52ed60b9c12280d48083008c1da80410086014a02ac0ad00f636a402a4053806e002c1da81c906ea02b40058057276a05841239275046a4bb44f784f1002a03a2021c00b039250fc0c440418022133c01b8483000a008c00884cf004e054c1488331039100fe00884cf006e120a011c011004e008c2408249008600fc0738163014e03040ed403f876a00440118481008609240208053072611740d7938902725dac01f4053818208140ff93e28083))) (q (ReplayFast.packedGroup 5 0x3c23583330abe18ac1da867510ce1e0400f824f03120584a1f8338801f001c245813508e200740ea87b309022a4c061816b06625ab2003c015001e00bc00e8023002e10446db86f500660a0405294431b52005c98d807d001a006c1a9960901ba1c6c1db861b000e436401280188067326c1998be88047005400780a5003a010c1da80232ed61bd40308039276e208c42f8033014a328c01b8bee80733274019c355029e04da00ac00f003a075400a801702fa3afc2088bef064a31da00ac0a5003a0ed4240801300aa08949db8823104a1d142db800502960132007c015001e4c6c02b8247287e4ed400b84f100465dac0d080950dea3a3a007c0150d5e003c00b84111b6e1bd4048944302e600ac013c039048600cc1ab400f80860ed401189f52ed6109437a800e8047004c6db809b010a052200ac02326360a9401181610d5e013c00e802302c21ecc02b804324ea091ca1f801509e222cc58785ca80471abc01383c9090202640668357002e022c01980230969009e0ea801d004e3afc00b8b0f0821009e0ea80a5003a010c1da8631002601540c4946b004e031c34683830e36064403a4037831a31da00cd27b003100d65238062800300041af40338382018a015c38900c500a60768062804f0af40314023856e018a00fc00104f9006e0008f988033000486f400f80024332006c00121dd00260008f9e8007020c3c44001800200640098183003a010c0048003001e0e6c008888b00190006000801b002e002600e80430011006e000827504ee00a2004c00903aa00da007c0030012000401482fb1df9000e17782f500050036004903d05f6458a004c00f003a003400080090086005a007c617001a42e40799418801b00340218018801b000400b800f0c2e51540068001047227d40098189030e0c5418b8215229e012a007c00f0033000400b400f801e045400c800100c60ecc02884fa803308e4141800f017600040e4801300a600440c1815517d2122c780820500ba198a007c0ad00360004007801900e2000411c91a3003e09cc02f802302463a3a00cc001047204f40c5803104ee09a400183011fa6396c88b802b0b82452a007c01907660044b8982390002008c1cd800f0006111402d40238d7e11142be400f80025c4c00f8239006a148492b876f0e4e003c64584450046048c906400f801e291421f81bf20d6048c836401f813e12c40918f008037007411c818b007a590200cc957114e2522000c01d00fa026c1da8027003e006c02380330122066401d80630072019405f8019003a03e419481c900024dfc60984c50646305a01cc04705bd006e00f801d00fa) (q (ReplayFast.packedGroup 4 0x20c14d800301b61c6c136800f017202f4000400f800e002404180490022000c1368005003a167c00b8019186d0026003802d000a0044005801d001219a400b841106520ccc0098091001e0d541a88b71063a510a007c013015200ac5bf4009800e00b400280110016007400480170822024400680f9064a003c1aa8351175a0104097937e801f2f5c0158cf8801b001c00880170126075404c808b02fa00d41ab4009800e00b40028011003a005c0098411064a0cc40048b6b06aa2bb2004c005000e00440ea8ebf02fa2d02002c0070022007435780050106000c2ce800f04d9000e003801101b6137414d80ad003a002406080c50102000c0f78030800b001c008801d001a0014007c01700320722002c00d000e00b4008801d000a005c0e4841101220c940078099005603ea007c1d5001d00160038011003a001400b801306621042007c0d71d7e045a006c007002202b42ce801726360032003c007001e036c0418049002e10446db86f503c601b40b98026801f00fc003c007003a122c0078017002a11ac00cc3330821005600b848b003a07542088ebf064a119a007c007091611c4052801d001e11e41aa8137002a11ac199855f14710056003800f08f20d5409b80a508e21c0400e8351090211842ac80c2801f001c24580a5003a) (ReplayFast.packedGroup 2 0x70022000c010800700220004005801d066a0ca419980c3090e005ca21937f0c36024c04880048007001c0088021000e0044000800b003a000c006801701f2024c04883250526510c9bf861b000b00a442140038002007406183310025000600380ad003a004400280090092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37284 : (runProg 6 (evenMask 217) (s37284,get4 s37284 0) p37284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h46 h84 h86 h88 h90 h94 h96 h100 h102 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37284 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R Z7033 u46 46),(R u1 Z3 1)⟩,⟨(R u15 Z734 15),(R Z4612 u102 102),Z7768,(R u15 Z734 15)⟩,⟨(R u104 Z2007 104),(R (R Z5223 u84 84) u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2912,(R Z6248 u92 92),Z2912,Z2912⟩⟩,⟨⟨Z147,Z3884,(R (R Z7163 u44 44) u46 46),Z147⟩,⟨(R Z996 u24 24),(R Z4780 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u100 Z2288 100),(R (R Z5385 u86 86) u102 102),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3111,Z6571,Z3111,Z3111⟩⟩,⟨⟨(R Z375 u40 40),Z4140,Z7304,(R Z375 u40 40)⟩,⟨Z1308,(R Z4932 u84 84),Z1308,Z1308⟩,⟨(R u113 Z2535 113),(R Z5791 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z6738,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z562,(R Z4310 u86 86),(R Z7601 u46 46),Z562⟩,⟨Z1783,(R Z5073 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z6063,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3515,Z6895,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,Z7052,(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4680,(R Z7811 u44 44),(R u15 Z763 15)⟩,⟨(R u42 Z2084 42),(R Z5253 u84 84),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2958 113),(R Z6336 u46 46),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3988 u86 86),Z7185,(R u1 Z211 1)⟩,⟨Z1095,(R (R Z4817 u90 90) u102 102),Z1095,Z1095⟩,⟨Z2342,(R Z5416 u86 86),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z6615 u46 46),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,Z7361,(R u1 Z415 1)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z4957 u102 102),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2551 49),Z5831,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,Z6764,Z3351,Z3351⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4358,(R Z7644 u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u100 Z1852 100),(R Z5111 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2771,Z6104,Z2771,Z2771⟩,⟨Z3553,Z6916,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R Z7102 u44 44),(R u1 Z44 1)⟩,⟨Z888,Z4720,(R (R Z7845 u44 44) u46 46),Z888⟩,⟨(R u42 Z2145 42),(R Z5299 u84 84),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6447,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z261,Z4036,Z7226,Z261⟩,⟨Z1167,Z4877,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5555 u90 90) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,(R Z6679 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u42 Z469 42),(R Z4224 u84 84),(R Z7426 u92 92),(R u42 Z469 42)⟩,⟨(R u94 Z1478 94),Z4990,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2608 49),Z5960,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3432,(R Z6820 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z656 79),(R Z4412 u90 90),(R (R Z7679 u44 44) u92 92),(R u79 Z656 79)⟩,⟨Z1874,Z5167,Z1874,Z1874⟩,⟨(R u63 Z2815 63),(R Z6151 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,Z6969,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R Z7132 u44 44),(R u1 Z91 1)⟩,⟨(R Z966 u84 84),Z4750,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2231,(R (R Z5328 u86 86) u90 90),Z2231,Z2231⟩,⟨(R u127 Z3061 127),Z6535,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4072,(R Z7268 u46 46),(R u15 Z305 15)⟩,⟨Z1260,Z4906,Z1260,Z1260⟩,⟨(R u49 Z2514 49),(R Z5584 u90 90),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z6711,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4268 u86 86),(R Z7568 u92 92),(R (R Z511 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5051,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6016 u46 46),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3464,(R Z6870 u46 46),Z3464,Z3464⟩⟩,⟨⟨(R u94 Z703 94),Z4498,Z7745,(R u94 Z703 94)⟩,⟨(R Z1922 u102 102),(R (R (R Z5199 u84 84) u86 86) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,Z6195,Z2860,Z2860⟩,⟨Z3668,Z7007,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z7037,(R u1 Z8 1)⟩,⟨(R u15 Z739 15),(R Z4620 u102 102),(R Z7790 u44 44),(R u15 Z739 15)⟩,⟨Z2019,(R (R Z5231 u84 84) u90 90),Z2019,Z2019⟩,⟨(R u49 Z2927 49),Z6272,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3895,(R Z7167 u46 46),(R Z165 u36 36)⟩,⟨Z1048,(R (R Z4785 u86 86) u90 90),Z1048,Z1048⟩,⟨Z2313,(R (R Z5389 u86 86) u102 102),Z2313,Z2313⟩,⟨(R (R Z3122 u92 92) u128 128),(R Z6583 u44 44),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4154 u102 102),Z7329,(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,(R Z4936 u84 84),Z1341,Z1341⟩,⟨(R u113 Z2539 113),(R Z5803 u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,Z6747,Z3320,Z3320⟩⟩,⟨⟨Z579,Z4320,Z7611,Z579⟩,⟨(R Z1789 u36 36),(R (R Z5079 u86 86) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6071,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z6899,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7065,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4694,Z7815,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2090 42),(R Z5257 u84 84),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u42 Z2977 42),Z6348,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3996 u90 90),Z7192,(R u65 Z225 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4823 u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2347,(R Z5429 u90 90),Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6628,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4191 u84 84) u86 86),(R Z7389 u44 44),(R u65 Z437 65)⟩,⟨Z1398,(R (R Z4970 u90 90) u102 102),Z1398,Z1398⟩,⟨(R u113 Z2571 113),Z5859,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3359,Z6776,Z3359,Z3359⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4366,(R Z7649 u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5118 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2776,Z6120,Z2776,Z2776⟩,⟨Z3566,Z6929,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,Z7106,(R u65 Z64 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4733,(R Z7849 u46 46),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u46 46),(R Z5303 u84 84),(R (R (R u42 Z2159 42) u44 44) u46 46),(R (R (R u42 Z2159 42) u44 44) u46 46)⟩,⟨(R u63 Z3023 63),(R Z6459 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z268,Z4046,(R Z7235 u92 92),Z268⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4890,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5562 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,(R Z6687 u44 44),Z3220,Z3220⟩⟩,⟨⟨Z473,(R Z4240 u84 84),(R Z7432 u92 92),Z473⟩,⟨(R u94 Z1482 94),(R Z5021 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2623 113),(R Z5983 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R (R Z6825 u46 46) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z660 79),(R Z4436 u102 102),(R (R Z7683 u46 46) u92 92),(R u79 Z660 79)⟩,⟨Z1887,Z5171,Z1887,Z1887⟩,⟨(R u63 Z2826 63),Z6159,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,(R Z6974 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,Z7136,(R u1 Z104 1)⟩,⟨Z973,Z4756,Z973,Z973⟩,⟨Z2238,(R (R Z5336 u86 86) u90 90),Z2238,Z2238⟩,⟨Z3071,Z6547,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z328 79),Z4092,Z7282,(R u79 Z328 79)⟩,⟨(R Z1285 u90 90),Z4917,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2522 49),(R Z5621 u102 102),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3247 63),Z6715,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4280 u86 86) u102 102),(R Z7575 u92 92),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5055,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z6027,Z2684,Z2684⟩,⟨Z3489,(R Z6876 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u94 Z707 94),Z4508,(R Z7755 u46 46),(R u94 Z707 94)⟩,⟨Z1934,(R (R Z5204 u84 84) u86 86),Z1934,Z1934⟩,⟨(R (R Z2882 u24 24) u40 40),Z6204,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3675,Z7013,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z7043,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4634,Z7796,(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5238 u84 84) u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2940 113),Z6288,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3959,Z7171,(R u100 Z176 100)⟩,⟨(R Z1070 u86 86),(R Z4791 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2327,(R Z5394 u86 86),Z2327,Z2327⟩,⟨(R u63 Z3126 63),Z6591,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4168,(R (R Z7339 u46 46) u92 92),(R u88 Z391 88)⟩,⟨Z1364,(R (R Z4943 u86 86) u102 102),Z1364,Z1364⟩,⟨(R u49 Z2543 49),(R Z5813 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z6752 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z588 u44 44),Z4338,(R Z7624 u44 44),(R Z588 u44 44)⟩,⟨Z1817,(R Z5084 u86 86),Z1817,Z1817⟩,⟨Z2750,(R Z6087 u46 46),Z2750,Z2750⟩,⟨Z3531,(R Z6905 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R Z7077 u44 44),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4704,(R Z7836 u44 44),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2102,(R (R Z5281 u84 84) u102 102),Z2102,Z2102⟩,⟨(R u42 Z2984 42),Z6412,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4014 u102 102),Z7199,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z4836,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2390,(R Z5517 u90 90),Z2390,Z2390⟩,⟨Z3182,Z6663,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4198 u84 84) u90 90),(R Z7394 u46 46),(R u65 Z447 65)⟩,⟨Z1408,(R Z4975 u90 90),Z1408,Z1408⟩,⟨(R u113 Z2575 113),Z5870,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R Z6788 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4386 u90 90) u102 102),(R (R Z7656 u46 46) u92 92),(R u15 Z622 15)⟩,⟨(R u100 Z1860 100),Z5135,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6131,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3575,Z6937,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7112 u92 92),(R u65 Z68 65)⟩,⟨Z922,Z4738,Z922,Z922⟩,⟨(R Z2214 u44 44),(R Z5309 u84 84),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3036 63),(R (R Z6479 u46 46) u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4054 u84 84),Z7251,(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4898,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5573 u90 90),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R Z3224 u128 128),(R Z6695 u46 46),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z480,(R Z4250 u84 84),Z7459,Z480⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5028 u102 102),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2634 113),Z5995,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z6840,Z3452,Z3452⟩⟩,⟨⟨Z682,Z4454,(R Z7687 u92 92),Z682⟩,⟨Z1896,Z5189,Z1896,Z1896⟩,⟨(R u127 Z2841 127),Z6165,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3644,(R Z6980 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7146,(R u65 Z118 65)⟩,⟨Z980,Z4765,Z980,Z980⟩,⟨Z2274,(R (R Z5343 u86 86) u102 102),Z2274,Z2274⟩,⟨Z3093,(R Z6555 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z343 79),Z4120,(R Z7286 u44 44),(R u79 Z343 79)⟩,⟨Z1291,(R (R Z4921 u84 84) u86 86),Z1291,Z1291⟩,⟨(R u113 Z2527 113),Z5640,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z6723,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4294 u86 86),Z7589,(R u79 Z543 79)⟩,⟨Z1712,(R Z5060 u84 84),Z1712,Z1712⟩,⟨Z2700,Z6035,Z2700,Z2700⟩,⟨Z3496,Z6881,Z3496,Z3496⟩⟩,⟨⟨(R u94 Z717 94),(R Z4592 u102 102),(R Z7760 u44 44),(R u94 Z717 94)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5208 u84 84) u90 90),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u104 Z2888 104),(R Z6216 u44 44),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3684,(R Z7023 u46 46),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R Z7048 u44 44),(R u65 Z23 65)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4646,Z7807,(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5244 u84 84),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2952 113),Z6312,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,Z3980,(R Z7176 u92 92),Z194⟩,⟨Z1075,(R Z4797 u86 86),Z1075,Z1075⟩,⟨Z2338,(R Z5412 u86 86),Z2338,Z2338⟩,⟨(R u63 Z3140 63),Z6600,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4176,Z7356,Z406⟩,⟨Z1387,(R Z4949 u86 86),Z1387,Z1387⟩,⟨(R u49 Z2547 49),Z5823,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R Z6760 u46 46),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4350,(R Z7629 u46 46),Z593⟩,⟨(R u100 Z1848 100),(R Z5093 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2762,Z6095,Z2762,Z2762⟩,⟨Z3539,(R Z6912 u44 44),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R Z7095 u92 92),(R u1 Z40 1)⟩,⟨Z864,Z4712,Z7841,Z864⟩,⟨(R Z2133 u106 106),(R Z5288 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6436 u46 46),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z244,Z4028,Z7219,Z244⟩,⟨(R u88 Z1159 88),Z4847,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5528 u90 90),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R (R Z3201 u30 30) u46 46),Z6671,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z459,(R Z4208 u84 84),(R Z7419 u46 46),Z459⟩,⟨Z1447,(R Z4982 u102 102),Z1447,Z1447⟩,⟨Z2594,(R Z5938 u46 46),Z2594,Z2594⟩,⟨Z3395,Z6808,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z645 79),(R Z4401 u90 90),(R (R Z7673 u44 44) u92 92),(R u79 Z645 79)⟩,⟨(R u100 Z1864 100),(R Z5162 u102 102),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2806,Z6139,Z2806,Z2806⟩,⟨Z3589,Z6945,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R Z7116 u92 92),Z87⟩,⟨Z941,Z4746,Z941,Z941⟩,⟨Z2219,(R (R Z5318 u86 86) u102 102),Z2219,Z2219⟩,⟨(R u127 Z3050 127),(R Z6488 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4060 u86 86),Z7255,(R (R Z298 u86 86) u102 102)⟩,⟨Z1241,Z4902,Z1241,Z1241⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5579 u90 90),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),(R Z6700 u46 46),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4258 u86 86) u90 90),(R Z7484 u46 46),(R Z507 u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5034,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2654,Z6008,Z2654,Z2654⟩,⟨Z3458,Z6847,Z3458,Z3458⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4478 u102 102),Z7740,(R (R Z695 u30 30) u46 46)⟩,⟨Z1913,(R (R Z5193 u84 84) u86 86),Z1913,Z1913⟩,⟨(R u127 Z2850 127),Z6176,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3651,(R Z6997 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R Z7158 u44 44),(R u65 Z129 65)⟩,⟨Z990,(R (R Z4770 u84 84) u90 90),Z990,Z990⟩,⟨Z2278,(R (R Z5354 u86 86) u102 102),Z2278,Z2278⟩,⟨(R Z3097 u44 44),Z6563,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z353,(R Z4128 u86 86),Z7290,Z353⟩,⟨Z1298,(R Z4925 u84 84),Z1298,Z1298⟩,⟨(R u113 Z2531 113),Z5652,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z6729,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4302 u86 86),Z7594,(R u79 Z551 79)⟩,⟨(R u100 Z1754 100),(R Z5069 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2717 49),Z6051,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3505,Z6888,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),(R Z4604 u102 102),(R Z7764 u46 46),(R u15 Z728 15)⟩,⟨(R Z2001 u40 40),(R Z5219 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2897 104),Z6228,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3699,(R Z7029 u44 44),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7034,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R Z4614 u102 102),Z7774,(R u15 Z735 15)⟩,⟨(R u104 Z2009 104),(R (R (R Z5226 u84 84) u90 90) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),Z6256,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z153,Z3885,(R Z7164 u44 44),Z153⟩,⟨Z1023,(R Z4781 u84 84),Z1023,Z1023⟩,⟨(R Z2291 u106 106),(R (R Z5386 u86 86) u102 102),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3118 u128 128),Z6572,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4142,Z7305,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1311 u30 30),(R Z4933 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2536 113),(R Z5792 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z6742,Z3317,Z3317⟩⟩,⟨⟨Z565,(R Z4312 u86 86),Z7604,Z565⟩,⟨(R Z1786 u36 36),(R (R Z5074 u86 86) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2732 113),Z6064,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R Z6896 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7056 u92 92),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4684,(R Z7812 u46 46),(R u15 Z765 15)⟩,⟨(R u42 Z2086 42),(R Z5254 u84 84),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2965,Z6343,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z212 1),Z3990,Z7186,(R u1 Z212 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4818 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2343,(R Z5417 u86 86),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z6616 u46 46),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4188,Z7385,(R u1 Z424 1)⟩,⟨(R Z1393 u95 95),Z4962,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2568 113),Z5833,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R Z6767 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z613 u80 80),Z4360,(R Z7646 u92 92),(R Z613 u80 80)⟩,⟨(R u100 Z1853 100),(R Z5112 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2773,Z6108,Z2773,Z2773⟩,⟨Z3559,Z6917,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R Z7103 u46 46),(R u1 Z45 1)⟩,⟨Z889,Z4724,(R Z7846 u44 44),Z889⟩,⟨(R u42 Z2146 42),(R Z5300 u84 84),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6448,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z262,Z4038,(R Z7228 u92 92),Z262⟩,⟨Z1171,Z4878,Z1171,Z1171⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5556 u90 90) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3210 94),(R Z6680 u44 44),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z470,(R Z4232 u84 84),(R (R Z7429 u44 44) u92 92),Z470⟩,⟨(R u94 Z1479 94),(R Z4993 u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2610 49),Z5963,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R Z6821 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z657 79),(R Z4420 u90 90),(R (R Z7680 u44 44) u92 92),(R u79 Z657 79)⟩,⟨Z1875,Z5168,Z1875,Z1875⟩,⟨(R u63 Z2820 63),(R Z6152 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3620,Z6970,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R Z7133 u46 46),(R u1 Z92 1)⟩,⟨(R Z967 u84 84),(R Z4751 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2235,(R (R (R Z5331 u86 86) u90 90) u102 102),Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z6536,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4076,Z7270,(R u15 Z308 15)⟩,⟨Z1261,(R Z4907 u90 90),Z1261,Z1261⟩,⟨(R u49 Z2515 49),(R Z5585 u90 90),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z6712,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z512,(R (R Z4277 u86 86) u102 102),(R Z7569 u92 92),Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5052,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),Z6019,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3465,Z6872,Z3465,Z3465⟩⟩,⟨⟨Z704,Z4500,Z7746,Z704⟩,⟨Z1923,(R (R Z5200 u84 84) u86 86),Z1923,Z1923⟩,⟨Z2870,Z6196,Z2870,Z2870⟩,⟨Z3670,Z7010,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,Z7038,(R u1 Z9 1)⟩,⟨(R u15 Z741 15),Z4628,(R Z7791 u46 46),(R u15 Z741 15)⟩,⟨Z2029,(R (R Z5232 u84 84) u90 90),Z2029,Z2029⟩,⟨(R u49 Z2929 49),(R Z6276 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z166 u36 36),(R Z3911 u86 86),(R Z7168 u46 46),(R Z166 u36 36)⟩,⟨Z1063,(R Z4786 u86 86),Z1063,Z1063⟩,⟨(R Z2318 u46 46),(R Z5391 u86 86),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z6584 u44 44),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z380,(R Z4155 u102 102),Z7331,Z380⟩,⟨Z1343,(R Z4937 u86 86),Z1343,Z1343⟩,⟨(R u113 Z2540 113),(R Z5807 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,Z6748,Z3321,Z3321⟩⟩,⟨⟨Z582,Z4322,(R Z7618 u44 44),Z582⟩,⟨Z1791,(R Z5080 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6079,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,Z6900,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,Z7067,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4696,Z7817,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2093 42),(R (R Z5277 u84 84) u102 102),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨Z2978,(R Z6404 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z226 65),Z4000,Z7193,(R u65 Z226 65)⟩,⟨Z1129,(R Z4824 u90 90),Z1129,Z1129⟩,⟨Z2377,(R Z5477 u102 102),Z2377,Z2377⟩,⟨(R u127 Z3166 127),(R Z6655 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4192 u84 84) u86 86),(R Z7390 u44 44),(R u65 Z440 65)⟩,⟨Z1402,(R Z4971 u90 90),Z1402,Z1402⟩,⟨(R u113 Z2572 113),Z5863,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z6777,Z3372,Z3372⟩⟩,⟨⟨Z618,Z4368,(R Z7650 u92 92),Z618⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5124,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2778,(R Z6121 u92 92),Z2778,Z2778⟩,⟨Z3569,Z6930,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R Z7108 u92 92),(R u65 Z65 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4734 u84 84),(R Z7850 u46 46),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u46 46),(R Z5305 u84 84),(R (R (R u42 Z2162 42) u44 44) u46 46),(R (R (R u42 Z2162 42) u44 44) u46 46)⟩,⟨(R u63 Z3024 63),(R Z6460 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z269,Z4048,(R Z7236 u92 92),Z269⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4891,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5564 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3221 94),(R Z6688 u44 44),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4242 u84 84),(R Z7433 u92 92),(R u42 Z475 42)⟩,⟨(R u94 Z1483 94),(R Z5025 u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2624 113),(R Z5984 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,(R Z6826 u92 92),Z3439,Z3439⟩⟩,⟨⟨Z669,Z4440,(R (R Z7684 u46 46) u92 92),Z669⟩,⟨Z1892,Z5179,Z1892,Z1892⟩,⟨(R u127 Z2834 127),Z6160,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3639,(R (R Z6977 u44 44) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,Z7139,(R u65 Z115 65)⟩,⟨Z974,(R Z4759 u102 102),Z974,Z974⟩,⟨Z2240,(R (R Z5337 u86 86) u90 90),Z2240,Z2240⟩,⟨Z3080,Z6548,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z335 79),Z4106,(R (R Z7283 u44 44) u46 46),(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),Z4918,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2524 49),(R Z5622 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),Z6716,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4282 u86 86),(R Z7576 u92 92),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5056,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2687 100),Z6028,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3491,(R Z6878 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u94 Z714 94),Z4510,Z7756,(R u94 Z714 94)⟩,⟨Z1943,(R (R Z5205 u84 84) u86 86),Z1943,Z1943⟩,⟨(R (R Z2883 u24 24) u40 40),Z6211,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3677,Z7014,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7044,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4636,(R Z7803 u44 44),(R u79 Z751 79)⟩,⟨(R u104 Z2064 104),(R Z5239 u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2943 113),Z6291,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3974,Z7172,(R u100 Z182 100)⟩,⟨(R Z1071 u86 86),(R Z4793 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2328,(R Z5405 u86 86),Z2328,Z2328⟩,⟨(R u63 Z3127 63),Z6595,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4170,(R Z7340 u92 92),(R u104 Z392 104)⟩,⟨Z1366,(R Z4944 u86 86),Z1366,Z1366⟩,⟨(R u49 Z2544 49),(R Z5814 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z6754,Z3325,Z3325⟩⟩,⟨⟨(R Z589 u44 44),Z4340,(R Z7625 u44 44),(R Z589 u44 44)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5085 u86 86),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2753,(R Z6088 u46 46),Z2753,Z2753⟩,⟨Z3534,Z6907,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7079,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4706,(R Z7837 u46 46),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2109,(R (R Z5282 u84 84) u102 102),Z2109,Z2109⟩,⟨Z2987,Z6416,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z237 65),(R Z4016 u102 102),Z7201,(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4837,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5518 u90 90),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3198 u46 46),Z6664,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4200 u84 84) u90 90),Z7395,(R u65 Z449 65)⟩,⟨Z1409,(R Z4976 u90 90),Z1409,Z1409⟩,⟨(R u113 Z2576 113),Z5871,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3392,Z6790,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4388 u90 90) u102 102),(R (R Z7662 u44 44) u92 92),(R u15 Z630 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5157 u102 102),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6132,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3577,(R Z6941 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R (R Z7113 u44 44) u92 92),(R u65 Z69 65)⟩,⟨Z926,Z4739,Z926,Z926⟩,⟨Z2215,(R Z5310 u84 84),Z2215,Z2215⟩,⟨(R u63 Z3037 63),(R (R Z6480 u46 46) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4056 u84 84),(R Z7252 u44 44),(R Z295 u102 102)⟩,⟨Z1235,Z4899,Z1235,Z1235⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5574 u90 90),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3232 63),(R Z6696 u46 46),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z486,(R Z4252 u84 84),(R Z7480 u44 44),Z486⟩,⟨(R u94 Z1536 94),Z5031,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2635 113),Z5996,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,Z6842,Z3454,Z3454⟩⟩,⟨⟨(R Z692 u30 30),Z4456,Z7733,(R Z692 u30 30)⟩,⟨Z1897,Z5190,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6167,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3645,(R Z6981 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R Z7148 u46 46),(R u65 Z126 65)⟩,⟨Z984,Z4766,Z984,Z984⟩,⟨Z2275,(R Z5349 u86 86),Z2275,Z2275⟩,⟨(R Z3094 u44 44),(R Z6556 u46 46),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4122 u84 84),(R Z7287 u46 46),(R u79 Z344 79)⟩,⟨Z1292,(R Z4922 u84 84),Z1292,Z1292⟩,⟨(R u113 Z2528 113),Z5643,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z6726 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4296 u86 86),Z7591,(R u79 Z544 79)⟩,⟨(R u42 Z1729 42),(R (R Z5064 u84 84) u102 102),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2706 49),Z6036,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z6883,Z3498,Z3498⟩⟩,⟨⟨(R Z719 u80 80),(R Z4598 u102 102),(R Z7761 u44 44),(R Z719 u80 80)⟩,⟨Z1977,(R (R Z5213 u84 84) u102 102),Z1977,Z1977⟩,⟨(R u88 Z2889 88),(R Z6219 u46 46),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3686,Z7026,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z7049 u46 46),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4648,(R (R Z7808 u44 44) u46 46),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5245 u84 84),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2953 113),Z6316,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3982 u84 84),Z7178,(R u1 Z200 1)⟩,⟨Z1082,(R Z4798 u86 86),Z1082,Z1082⟩,⟨Z2339,(R Z5413 u86 86),Z2339,Z2339⟩,⟨(R u127 Z3151 127),Z6607,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4178,(R Z7357 u44 44),(R u1 Z408 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4950 u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u49 Z2548 49),Z5824,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3331,Z6761,Z3331,Z3331⟩⟩,⟨⟨Z595,Z4352,Z7630,Z595⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5101,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2767,Z6096,Z2767,Z2767⟩,⟨Z3540,(R Z6913 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7097,(R u1 Z41 1)⟩,⟨Z875,Z4714,Z7842,Z875⟩,⟨(R Z2134 u106 106),(R Z5289 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3013 u90 90),Z6443,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z247,Z4030,(R Z7222 u44 44),Z247⟩,⟨(R u88 Z1161 88),Z4848,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5529 u90 90),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R (R Z3202 u30 30) u46 46),Z6672,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨Z460,(R (R Z4218 u84 84) u102 102),Z7420,Z460⟩,⟨(R Z1469 u30 30),Z4987,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2596 49),Z5955,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R Z6813 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z646 79),(R Z4404 u90 90),(R (R Z7674 u46 46) u92 92),(R u79 Z646 79)⟩,⟨(R u100 Z1868 100),(R Z5163 u102 102),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u63 Z2808 63),Z6140,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,(R Z6959 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R Z7117 u92 92),Z88⟩,⟨Z960,Z4747,Z960,Z960⟩,⟨Z2225,(R Z5321 u86 86),Z2225,Z2225⟩,⟨(R u127 Z3051 127),(R Z6489 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4062,Z7256,(R (R Z299 u86 86) u102 102)⟩,⟨Z1242,Z4903,Z1242,Z1242⟩,⟨(R u104 Z2491 104),(R Z5581 u90 90),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3236 63),Z6703,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4260 u86 86) u90 90),(R Z7485 u46 46),(R (R Z508 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5046,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2656,(R Z6011 u44 44),Z2656,Z2656⟩,⟨Z3460,Z6860,Z3460,Z3460⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4480 u102 102),Z7742,(R (R Z696 u30 30) u46 46)⟩,⟨(R Z1918 u102 102),(R (R (R Z5194 u84 84) u86 86) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6184,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3661,Z6998,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R Z7159 u46 46),(R u65 Z130 65)⟩,⟨(R Z991 u24 24),(R Z4771 u84 84),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u100 Z2285 100),(R Z5360 u86 86),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3099,Z6564,Z3099,Z3099⟩⟩,⟨⟨Z354,Z4130,Z7291,Z354⟩,⟨Z1302,(R (R Z4928 u84 84) u102 102),Z1302,Z1302⟩,⟨(R u113 Z2532 113),Z5703,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z6731,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4304 u86 86),Z7596,(R u79 Z555 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5070 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2718 49),Z6052,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3506,(R Z6889 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),(R Z4606 u102 102),(R Z7765 u46 46),(R u15 Z730 15)⟩,⟨(R Z2002 u40 40),(R Z5220 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2898 88),Z6231,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3703,(R Z7030 u44 44),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,Z7035,(R u1 Z6 1)⟩,⟨(R u15 Z736 15),(R Z4616 u102 102),(R Z7782 u44 44),(R u15 Z736 15)⟩,⟨(R u104 Z2010 104),(R (R Z5227 u84 84) u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),Z6260,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z158,Z3886,(R Z7165 u44 44),Z158⟩,⟨Z1025,(R Z4782 u84 84),Z1025,Z1025⟩,⟨Z2295,(R (R Z5387 u86 86) u102 102),Z2295,Z2295⟩,⟨(R (R Z3119 u92 92) u128 128),Z6579,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4144,(R Z7320 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1313 u30 30),(R Z4934 u84 84),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u113 Z2537 113),(R Z5794 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z6743 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z567,(R Z4314 u90 90),(R Z7607 u44 44),Z567⟩,⟨(R Z1787 u36 36),(R Z5075 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2733 113),Z6067,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,(R Z6897 u46 46),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,Z7058,(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4688,(R Z7813 u46 46),(R u15 Z767 15)⟩,⟨(R u42 Z2087 42),(R Z5255 u84 84),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2966,Z6344,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),Z3992,Z7189,(R u1 Z213 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4820 u90 90),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2344,(R (R Z5422 u90 90) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z6623,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4189 u84 84) u86 86),Z7387,(R u1 Z426 1)⟩,⟨Z1396,Z4963,Z1396,Z1396⟩,⟨(R u113 Z2569 113),Z5853,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3355,Z6771,Z3355,Z3355⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4362,(R (R Z7647 u44 44) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u100 Z1854 100),(R Z5113 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2774,Z6112,Z2774,Z2774⟩,⟨Z3560,(R Z6920 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,Z7104,(R u65 Z62 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4728,(R Z7847 u44 44),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u42 Z2156 42),(R Z5301 u84 84),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3018,(R Z6455 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z263,Z4040,(R (R Z7233 u44 44) u92 92),Z263⟩,⟨Z1174,Z4879,Z1174,Z1174⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5557 u90 90) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3212 94),(R Z6683 u44 44),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z471,(R Z4236 u84 84),(R (R Z7430 u46 46) u92 92),Z471⟩,⟨(R u94 Z1480 94),Z4998,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2621 113),Z5964,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R Z6823 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z658 79),Z4424,(R (R Z7681 u44 44) u92 92),(R u79 Z658 79)⟩,⟨Z1879,Z5169,Z1879,Z1879⟩,⟨(R u63 Z2821 63),(R Z6155 u46 46),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3632,(R Z6972 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,Z7134,(R u1 Z101 1)⟩,⟨Z969,(R Z4752 u86 86),Z969,Z969⟩,⟨Z2236,(R (R Z5332 u86 86) u90 90),Z2236,Z2236⟩,⟨(R u127 Z3063 127),Z6539,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4086 u102 102),(R Z7278 u44 44),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R Z4912 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2518 49),(R Z5586 u90 90),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),Z6713,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4278 u86 86) u102 102),(R (R Z7573 u44 44) u92 92),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5053,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z6023,Z2678,Z2678⟩,⟨Z3467,Z6873,Z3467,Z3467⟩⟩,⟨⟨(R u94 Z705 94),Z4502,Z7747,(R u94 Z705 94)⟩,⟨Z1930,(R (R Z5202 u84 84) u86 86),Z1930,Z1930⟩,⟨(R Z2880 u40 40),Z6199,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3671,(R Z7011 u44 44),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3719,Z7040,(R u1 Z10 1)⟩,⟨(R u79 Z747 79),Z4632,(R Z7793 u46 46),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5233 u84 84) u90 90),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2930 49),(R Z6280 u46 46),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3950,(R Z7169 u46 46),(R Z167 u36 36)⟩,⟨Z1064,(R Z4787 u86 86),Z1064,Z1064⟩,⟨(R Z2319 u46 46),(R Z5392 u86 86),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3124,(R Z6587 u46 46),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z382 88),(R Z4156 u102 102),(R Z7333 u92 92),(R u88 Z382 88)⟩,⟨Z1350,(R (R Z4938 u86 86) u90 90),Z1350,Z1350⟩,⟨Z2541,(R Z5811 u102 102),Z2541,Z2541⟩,⟨Z3322,Z6749,Z3322,Z3322⟩⟩,⟨⟨Z586,Z4324,Z7622,Z586⟩,⟨(R u100 Z1796 100),(R Z5082 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),(R Z6083 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3527,Z6901,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,Z7069,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4698,(R (R Z7833 u44 44) u46 46),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,(R (R Z5279 u84 84) u102 102),Z2095,Z2095⟩,⟨(R u42 Z2981 42),Z6409,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4002,(R Z7197 u44 44),(R u65 Z227 65)⟩,⟨Z1141,(R Z4825 u90 90),Z1141,Z1141⟩,⟨Z2378,(R Z5479 u102 102),Z2378,Z2378⟩,⟨Z3175,(R Z6656 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),(R Z4194 u84 84),(R Z7391 u44 44),(R u65 Z441 65)⟩,⟨Z1403,(R Z4973 u90 90),Z1403,Z1403⟩,⟨(R u113 Z2573 113),Z5864,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,Z6778,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z619 15),(R Z4372 u90 90),(R Z7651 u92 92),(R u15 Z619 15)⟩,⟨(R u100 Z1858 100),Z5125,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2800 u102 102),(R Z6123 u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3570,(R Z6934 u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R Z7109 u92 92),(R u65 Z66 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4735 u86 86),(R Z7851 u46 46),(R (R Z915 u86 86) u90 90)⟩,⟨Z2189,(R Z5307 u84 84),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z6472 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z270,Z4049,(R Z7237 u92 92),Z270⟩,⟨(R u88 Z1218 88),Z4893,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5565 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3222 94),(R Z6691 u46 46),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z476,(R Z4244 u84 84),Z7450,Z476⟩,⟨(R Z1499 u95 95),(R Z5026 u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2632 113),Z5991,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3445,(R Z6827 u92 92),Z3445,Z3445⟩⟩,⟨⟨Z671,Z4448,(R Z7685 u92 92),Z671⟩,⟨Z1893,Z5187,Z1893,Z1893⟩,⟨(R u127 Z2837 127),Z6163,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3641,(R (R Z6978 u46 46) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R Z7141 u46 46),(R u65 Z116 65)⟩,⟨Z978,Z4760,Z978,Z978⟩,⟨Z2241,(R (R Z5338 u86 86) u90 90),Z2241,Z2241⟩,⟨Z3086,(R Z6551 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z340 79),Z4108,(R Z7284 u44 44),(R u79 Z340 79)⟩,⟨Z1287,Z4919,Z1287,Z1287⟩,⟨(R u113 Z2525 113),(R Z5623 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R Z6719 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4284 u86 86),(R Z7577 u92 92),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5057 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2690 100),Z6031,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3493,(R Z6879 u46 46),Z3493,Z3493⟩⟩,⟨⟨Z715,Z4512,Z7758,Z715⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5206 u84 84) u86 86),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6212,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3680,Z7015,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7045,(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4640,(R Z7804 u46 46),(R u79 Z753 79)⟩,⟨(R u104 Z2066 104),(R Z5241 u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2946 113),Z6292,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3976,Z7173,(R u100 Z185 100)⟩,⟨(R Z1072 u86 86),(R Z4795 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2329,(R Z5408 u86 86),Z2329,Z2329⟩,⟨(R u63 Z3128 63),Z6596,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4172,(R Z7341 u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1381,(R Z4946 u86 86),Z1381,Z1381⟩,⟨(R u49 Z2545 49),(R Z5815 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,Z6756,Z3326,Z3326⟩⟩,⟨⟨(R Z590 u44 44),Z4346,(R Z7626 u44 44),(R Z590 u44 44)⟩,⟨(R u100 Z1846 100),(R Z5086 u86 86),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2755,Z6091,Z2755,Z2755⟩,⟨Z3536,Z6908,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7080,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4708,(R Z7838 u46 46),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2130 u106 106),(R (R Z5283 u84 84) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2992,Z6428,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),Z4018,(R Z7215 u92 92),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),Z4841,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5519 u90 90),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3199 u30 30),Z6667,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4204 u84 84),Z7413,(R u65 Z450 65)⟩,⟨Z1410,(R Z4977 u90 90),Z1410,Z1410⟩,⟨(R u113 Z2577 113),Z5872,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3393,Z6791,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z634 15),(R Z4392 u90 90),(R (R Z7663 u46 46) u92 92),(R u15 Z634 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5159 u102 102),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6135,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3578,(R Z6942 u46 46),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R (R Z7114 u46 46) u92 92),(R u65 Z70 65)⟩,⟨Z939,(R Z4742 u102 102),Z939,Z939⟩,⟨Z2217,(R Z5311 u84 84),Z2217,Z2217⟩,⟨(R u127 Z3045 127),(R Z6483 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4057 u86 86),(R Z7253 u46 46),(R (R Z296 u86 86) u102 102)⟩,⟨Z1236,Z4900,Z1236,Z1236⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5575 u90 90),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3233 63),(R Z6697 u46 46),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z496,(R Z4254 u86 86),(R Z7481 u44 44),Z496⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5032,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2636 113),Z6000,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,(R Z6844 u46 46),Z3455,Z3455⟩⟩,⟨⟨(R Z693 u46 46),Z4460,Z7735,(R Z693 u46 46)⟩,⟨Z1911,Z5191,Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z6168,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3647,Z6995,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,Z7150,(R u65 Z127 65)⟩,⟨Z985,Z4767,Z985,Z985⟩,⟨(R u100 Z2276 100),(R Z5350 u86 86),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3095 u44 44),Z6559,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4124 u84 84),(R Z7288 u46 46),(R u79 Z346 79)⟩,⟨Z1296,(R (R Z4923 u84 84) u90 90),Z1296,Z1296⟩,⟨(R u113 Z2529 113),Z5648,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z6727 u46 46),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4298 u86 86),(R Z7592 u44 44),(R u79 Z545 79)⟩,⟨(R u42 Z1730 42),(R Z5065 u84 84),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2707 49),Z6040,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R Z4600 u102 102),(R Z7762 u44 44),(R u15 Z726 15)⟩,⟨Z1989,(R Z5214 u84 84),Z1989,Z1989⟩,⟨(R u104 Z2891 104),(R Z6220 u46 46),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3688,(R (R Z7027 u44 44) u46 46),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7050,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4676,(R Z7809 u44 44),(R u15 Z760 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5246 u84 84),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2955 113),Z6328,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3984 u84 84),(R Z7183 u44 44),(R u1 Z201 1)⟩,⟨Z1083,(R Z4813 u90 90),Z1083,Z1083⟩,⟨Z2340,(R Z5414 u86 86),Z2340,Z2340⟩,⟨(R u127 Z3152 127),(R Z6611 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4180,(R Z7358 u46 46),(R u1 Z411 1)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4951 u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u49 Z2549 49),Z5828,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3335,Z6762,Z3335,Z3335⟩⟩,⟨⟨Z600,Z4354,Z7631,Z600⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5106 u90 90) u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2768,Z6099,Z2768,Z2768⟩,⟨Z3542,Z6914,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7098,(R u1 Z42 1)⟩,⟨Z877,Z4716,(R (R Z7843 u44 44) u46 46),Z877⟩,⟨Z2135,(R Z5290 u84 84),Z2135,Z2135⟩,⟨(R (R Z3014 u90 90) u106 106),Z6444,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z249,Z4032,(R Z7223 u46 46),Z249⟩,⟨(R u88 Z1162 88),(R Z4872 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2401,(R Z5530 u90 90),Z2401,Z2401⟩,⟨(R (R Z3203 u30 30) u46 46),(R (R Z6675 u44 44) u46 46),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4220 u84 84) u102 102),Z7422,(R u42 Z463 42)⟩,⟨(R Z1470 u30 30),Z4988,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2597 49),Z5956,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,Z6817,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z647 79),(R Z4406 u90 90),(R Z7677 u92 92),(R u79 Z647 79)⟩,⟨Z1871,(R Z5164 u102 102),Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z6147,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R Z6967 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,Z7129,(R u1 Z89 1)⟩,⟨(R Z964 u84 84),Z4748,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2229,(R Z5323 u86 86),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z6491 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,Z4064,Z7263,Z300⟩,⟨Z1257,(R Z4904 u84 84),Z1257,Z1257⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5582 u90 90),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨(R u63 Z3237 63),Z6707,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4262 u86 86),Z7486,(R (R Z509 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5047,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2662,(R Z6012 u44 44),Z2662,Z2662⟩,⟨Z3462,Z6861,Z3462,Z3462⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4482,(R Z7743 u44 44),(R (R Z697 u30 30) u46 46)⟩,⟨(R Z1919 u102 102),(R (R Z5195 u84 84) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z6187 u92 92),Z2855,Z2855⟩,⟨Z3663,Z6999,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7160,Z141⟩,⟨(R Z992 u24 24),(R (R Z4775 u84 84) u102 102),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u100 Z2286 100),(R (R Z5382 u86 86) u102 102),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3100,Z6567,Z3100,Z3100⟩⟩,⟨⟨Z364,Z4132,Z7292,Z364⟩,⟨Z1303,(R Z4929 u84 84),Z1303,Z1303⟩,⟨(R u113 Z2533 113),Z5706,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z6735,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4306 u86 86),Z7597,(R u79 Z556 79)⟩,⟨Z1765,(R Z5071 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R Z6055 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3508,Z6891,Z3508,Z3508⟩⟩,⟨⟨(R u15 Z731 15),(R Z4608 u102 102),Z7766,(R u15 Z731 15)⟩,⟨(R u104 Z2004 104),(R Z5221 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6232,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3704,(R Z7031 u46 46),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7036,(R u1 Z7 1)⟩,⟨(R u15 Z737 15),(R Z4618 u102 102),Z7786,(R u15 Z737 15)⟩,⟨(R u104 Z2013 104),(R (R Z5230 u84 84) u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2926 49),Z6264,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3894,(R Z7166 u44 44),(R Z164 u36 36)⟩,⟨Z1046,(R Z4783 u84 84),Z1046,Z1046⟩,⟨Z2312,(R (R Z5388 u86 86) u102 102),Z2312,Z2312⟩,⟨(R (R Z3120 u92 92) u128 128),Z6580,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4153 u102 102),Z7322,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1314 u30 30),(R Z4935 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u113 Z2538 113),(R Z5795 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R Z6744 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z573,Z4318,Z7609,Z573⟩,⟨(R Z1788 u36 36),(R Z5076 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z6068,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,Z6898,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7062,(R u65 Z30 65)⟩,⟨Z811,Z4692,(R Z7814 u46 46),Z811⟩,⟨(R u42 Z2089 42),(R Z5256 u84 84),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2972,Z6347,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z221 65),(R Z3994 u90 90),(R Z7190 u92 92),(R u65 Z221 65)⟩,⟨(R Z1099 u24 24),(R Z4822 u90 90),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2345,(R Z5427 u90 90),Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6627,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4190 u84 84) u86 86),(R (R Z7388 u44 44) u46 46),(R u65 Z434 65)⟩,⟨Z1397,(R Z4966 u90 90),Z1397,Z1397⟩,⟨(R u113 Z2570 113),Z5857,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R Z6774 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4364,(R (R Z7648 u46 46) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5114 u90 90),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2775,Z6119,Z2775,Z2775⟩,⟨Z3564,(R Z6928 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7105,(R u65 Z63 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4732,(R Z7848 u44 44),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u46 46),(R Z5302 u84 84),(R (R (R u42 Z2157 42) u44 44) u46 46),(R (R (R u42 Z2157 42) u44 44) u46 46)⟩,⟨(R u63 Z3019 63),(R Z6456 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z267,Z4044,(R (R Z7234 u46 46) u92 92),Z267⟩,⟨(R Z1181 u95 95),Z4882,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5558 u90 90) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3213 94),(R Z6685 u44 44),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4238 u84 84),(R Z7431 u92 92),(R u42 Z472 42)⟩,⟨(R u94 Z1481 94),Z4999,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2622 113),Z5968,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3436,(R (R Z6824 u44 44) u92 92),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z659 79),(R Z4434 u102 102),(R (R Z7682 u46 46) u92 92),(R u79 Z659 79)⟩,⟨Z1886,Z5170,Z1886,Z1886⟩,⟨(R u63 Z2824 63),(R Z6156 u46 46),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3633,(R Z6973 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,Z7135,(R u1 Z103 1)⟩,⟨Z972,(R Z4754 u90 90),Z972,Z972⟩,⟨Z2237,(R (R Z5334 u86 86) u90 90),Z2237,Z2237⟩,⟨Z3068,Z6540,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),(R Z4088 u102 102),(R Z7279 u46 46),(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),Z4915,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2521 49),(R Z5617 u102 102),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3244 63),Z6714,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4279 u86 86) u102 102),(R (R Z7574 u46 46) u92 92),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5054,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2681 100),Z6024,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3488,(R Z6875 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z706,Z4504,(R Z7754 u44 44),Z706⟩,⟨Z1931,(R (R Z5203 u84 84) u86 86),Z1931,Z1931⟩,⟨(R Z2881 u24 24),Z6200,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3672,(R Z7012 u46 46),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R Z7041 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4633,Z7794,(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5234 u84 84) u90 90),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2932 49),Z6287,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z172,Z3958,Z7170,Z172⟩,⟨Z1065,(R (R Z4790 u86 86) u102 102),Z1065,Z1065⟩,⟨Z2326,(R Z5393 u86 86),Z2326,Z2326⟩,⟨(R u63 Z3125 63),(R Z6588 u46 46),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4160,(R (R Z7338 u44 44) u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1362,(R Z4939 u86 86),Z1362,Z1362⟩,⟨(R u49 Z2542 49),(R Z5812 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,Z6751,Z3323,Z3323⟩⟩,⟨⟨(R Z587 u44 44),(R Z4336 u102 102),(R (R Z7623 u44 44) u46 46),(R Z587 u44 44)⟩,⟨(R u100 Z1799 100),(R Z5083 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2745 113),(R Z6084 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3528,Z6904,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3767,(R Z7070 u92 92),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z4700,(R Z7835 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2099,(R (R Z5280 u84 84) u102 102),Z2099,Z2099⟩,⟨Z2983,Z6411,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z232 65),Z4004,(R Z7198 u46 46),(R u65 Z232 65)⟩,⟨Z1142,Z4835,Z1142,Z1142⟩,⟨Z2384,(R (R Z5512 u90 90) u102 102),Z2384,Z2384⟩,⟨Z3177,(R Z6660 u46 46),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R Z4196 u84 84),(R Z7392 u46 46),(R u65 Z446 65)⟩,⟨Z1404,(R Z4974 u90 90),Z1404,Z1404⟩,⟨(R u113 Z2574 113),Z5869,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3378,(R Z6781 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z621 15),(R Z4374 u90 90),(R (R Z7655 u44 44) u92 92),(R u15 Z621 15)⟩,⟨(R u100 Z1859 100),Z5130,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2801 u86 86),(R Z6124 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3572,Z6936,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R Z7110 u92 92),(R u65 Z67 65)⟩,⟨Z917,(R Z4737 u90 90),Z7852,Z917⟩,⟨(R Z2212 u44 44),(R Z5308 u84 84),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3030 63),(R (R Z6476 u44 44) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z272,Z4052,Z7249,Z272⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4894,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2454,(R Z5572 u90 90),Z2454,Z2454⟩,⟨(R u94 Z3223 94),(R Z6692 u46 46),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4248 u84 84),Z7451,(R u42 Z478 42)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5027 u102 102),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2633 113),Z5992,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R Z6828 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z676,Z4452,(R Z7686 u92 92),Z676⟩,⟨Z1894,Z5188,Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z6164,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3642,(R Z6979 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,Z7144,(R u65 Z117 65)⟩,⟨Z979,Z4764,Z979,Z979⟩,⟨(R u100 Z2273 100),(R (R Z5339 u86 86) u90 90),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3092 u44 44),(R Z6552 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4112,(R Z7285 u44 44),(R u79 Z341 79)⟩,⟨Z1290,Z4920,Z1290,Z1290⟩,⟨(R u113 Z2526 113),Z5628,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z6721,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4290 u86 86),Z7588,(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5059 u84 84) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u84 84),Z6032,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3495,(R Z6880 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u94 Z716 94),(R Z4590 u102 102),(R (R Z7759 u44 44) u46 46),(R u94 Z716 94)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5207 u84 84) u86 86),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6215 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3682,(R Z7022 u44 44),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z7047,(R u65 Z22 65)⟩,⟨(R u79 Z755 79),Z4644,Z7806,(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5243 u84 84),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2947 113),Z6311,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3978,Z7175,(R Z188 u84 84)⟩,⟨(R Z1074 u86 86),(R Z4796 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2330,(R Z5409 u86 86),Z2330,Z2330⟩,⟨(R u63 Z3137 63),Z6599,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4174,(R Z7342 u92 92),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1382,(R Z4948 u86 86),Z1382,Z1382⟩,⟨(R u49 Z2546 49),(R Z5816 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R Z6759 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R Z591 u44 44),Z4348,(R Z7627 u46 46),(R Z591 u44 44)⟩,⟨(R u100 Z1847 100),(R Z5087 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2757,Z6093,Z2757,Z2757⟩,⟨Z3538,Z6909,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7081,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4710,(R Z7839 u46 46),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2131 u106 106),(R (R Z5284 u84 84) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,(R Z6435 u46 46),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),Z4020,Z7217,(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z4846,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2397 u106 106),(R Z5520 u90 90),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R (R Z3200 u30 30) u46 46),Z6668,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4206 u84 84),(R Z7418 u44 44),(R u65 Z452 65)⟩,⟨Z1414,(R Z4978 u90 90),Z1414,Z1414⟩,⟨Z2593,Z5882,Z2593,Z2593⟩,⟨Z3394,(R Z6806 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z643,(R Z4400 u90 90),(R Z7665 u92 92),Z643⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5161 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6136,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3579,Z6943,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R Z7115 u92 92),(R u65 Z71 65)⟩,⟨Z940,Z4743,Z940,Z940⟩,⟨Z2218,(R Z5312 u84 84),Z2218,Z2218⟩,⟨(R u127 Z3049 127),(R Z6487 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4058 u86 86),Z7254,(R (R Z297 u86 86) u102 102)⟩,⟨Z1239,Z4901,Z1239,Z1239⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5577 u90 90),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3234 63),(R Z6699 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4256 u86 86),(R Z7482 u44 44),(R Z506 u90 90)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5033,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2647,Z6007,Z2647,Z2647⟩,⟨Z3456,Z6846,Z3456,Z3456⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4468,(R Z7736 u44 44),(R (R Z694 u30 30) u46 46)⟩,⟨Z1912,Z5192,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6172,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3649,(R Z6996 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,Z7151,(R u65 Z128 65)⟩,⟨Z986,(R (R Z4768 u84 84) u86 86),Z986,Z986⟩,⟨(R u100 Z2277 100),(R Z5351 u86 86),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3096 u44 44),Z6560,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z349,(R Z4126 u86 86),(R Z7289 u46 46),Z349⟩,⟨Z1297,(R Z4924 u84 84),Z1297,Z1297⟩,⟨(R u113 Z2530 113),Z5650,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z6728,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4300 u86 86),(R Z7593 u46 46),(R u79 Z550 79)⟩,⟨(R Z1735 u36 36),(R Z5067 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2713 49),Z6044,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3503,Z6886,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z727 15),(R Z4602 u102 102),(R Z7763 u46 46),(R u15 Z727 15)⟩,⟨Z1990,(R Z5218 u84 84),Z1990,Z1990⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6223,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3697,(R Z7028 u44 44),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,Z7051,(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4678,(R Z7810 u44 44),(R u15 Z762 15)⟩,⟨Z2083,(R (R Z5249 u84 84) u102 102),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6331 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3986 u86 86),(R Z7184 u46 46),(R u1 Z207 1)⟩,⟨Z1086,(R Z4814 u90 90),Z1086,Z1086⟩,⟨Z2341,(R Z5415 u86 86),Z2341,Z2341⟩,⟨(R u127 Z3153 127),(R Z6612 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4184,Z7359,(R u1 Z414 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4952 u90 90),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2550 49),Z5829,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3341,Z6763,Z3341,Z3341⟩⟩,⟨⟨Z606,Z4356,Z7632,Z606⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5109 u90 90),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2769,Z6103,Z2769,Z2769⟩,⟨Z3543,Z6915,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,Z7101,(R u1 Z43 1)⟩,⟨Z887,Z4718,(R (R Z7844 u44 44) u46 46),Z887⟩,⟨(R u42 Z2144 42),(R Z5291 u84 84),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6445,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z251,Z4034,Z7225,Z251⟩,⟨(R u88 Z1165 88),(R Z4874 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5551 u90 90) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,(R (R Z6676 u44 44) u46 46),Z3208,Z3208⟩⟩,⟨⟨Z465,(R Z4222 u84 84),(R Z7424 u92 92),Z465⟩,⟨(R Z1471 u30 30),Z4989,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2598 49),Z5959,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z6819 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),(R Z4408 u90 90),(R (R (R Z7678 u44 44) u46 46) u92 92),(R u79 Z648 79)⟩,⟨Z1873,Z5166,Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z6148,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,Z6968,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,Z7131,(R u1 Z90 1)⟩,⟨(R Z965 u84 84),Z4749,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2230,(R (R Z5327 u86 86) u90 90),Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z6492 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4068 u90 90),(R Z7267 u44 44),(R u15 Z302 15)⟩,⟨Z1259,(R Z4905 u86 86),Z1259,Z1259⟩,⟨(R u49 Z2509 49),(R Z5583 u90 90),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z6708,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4266 u86 86),Z7488,(R (R Z510 u90 90) u106 106)⟩,⟨Z1659,Z5048,Z1659,Z1659⟩,⟨Z2665,(R Z6015 u46 46),Z2665,Z2665⟩,⟨Z3463,Z6862,Z3463,Z3463⟩⟩,⟨⟨Z702,Z4484,(R Z7744 u46 46),Z702⟩,⟨(R Z1920 u102 102),(R (R Z5196 u84 84) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,(R Z6188 u92 92),Z2859,Z2859⟩,⟨Z3665,Z7000,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z146,Z3882,Z7162,Z146⟩,⟨(R Z995 u24 24),(R Z4776 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2287,(R (R Z5384 u86 86) u102 102),Z2287,Z2287⟩,⟨Z3105,Z6568,Z3105,Z3105⟩⟩,⟨⟨(R Z374 u24 24),(R Z4136 u90 90),(R Z7295 u92 92),(R Z374 u24 24)⟩,⟨Z1304,(R Z4931 u84 84),Z1304,Z1304⟩,⟨(R u113 Z2534 113),(R Z5790 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z6736 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4308 u86 86),(R Z7600 u44 44),(R u79 Z557 79)⟩,⟨Z1782,(R Z5072 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2727 113),(R Z6056 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3510,Z6893,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z732 15),(R Z4610 u102 102),Z7767,(R u15 Z732 15)⟩,⟨(R u104 Z2006 104),(R (R Z5222 u84 84) u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6244,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3707,(R Z7032 u46 46),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37284 ok37284)
