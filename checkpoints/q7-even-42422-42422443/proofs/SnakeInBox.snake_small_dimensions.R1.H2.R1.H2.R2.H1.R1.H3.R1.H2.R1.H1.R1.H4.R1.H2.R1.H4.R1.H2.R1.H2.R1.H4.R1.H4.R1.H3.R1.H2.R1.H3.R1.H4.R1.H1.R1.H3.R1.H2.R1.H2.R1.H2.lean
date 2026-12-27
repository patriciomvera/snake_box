import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s14265 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1004400583371014164) (lf 90117) (lf 90117)) (node (lf 9224227824150619963546) (lf 120954064437284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1135039063399416036) (lf 102265520603160)) (node (node (lf 79174300680324) (lf 860290894866645042) (lf 79174300680324) (lf 79174300680324)) (lf 59928551710733) (lf 68726792364093) (lf 9664200720)) (node (node (lf 6107144219) (lf 945837291111350280) (lf 6107144219) (lf 6107144219)) (lf 51133398278171) (lf 3293461) (lf 622656)) (node (node (lf 15100813469) (lf 81366410887188) (lf 15100813469) (lf 15100813469)) (lf 876645) (lf 3539279) (lf 123153356161108))) (node (node (node (lf 7158066364012550996100) (lf 122605479559188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 532543) (lf 8707773033276978577468) (lf 532543) (lf 532543)) (lf 62129856946281) (lf 13087752250)) (node (node (lf 10035172900632860393480) (lf 1004418179181199434) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 8781650092016033906830) (lf 2105595) (lf 10469212184)) (node (node (lf 51129505521677) (lf 129756868476936) (lf 51129505521677) (lf 51129505521677)) (lf 53332555817045) (lf 3326245) (lf 123159127523406)) (node (node (lf 10994520702000933650442) (lf 8117414150532183326740) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 8929278100447367282850) (lf 3318163) (lf 81370235961352))) (node (node (node (lf 4764917767) (lf 12818645028) (lf 4764917767) (lf 4764917767)) (node (lf 178127595208708) (lf 945866980207509578) (lf 178127595208708) (lf 178127595208708)) (lf 13724936103172250681444) (lf 16912769148)) (node (node (lf 5570453523) (lf 1062964968028889170) (lf 5570453523) (lf 5570453523)) (lf 981902380672499858) (lf 8658034785) (lf 10469507100)) (node (node (lf 121508719730829) (lf 76972793561100) (lf 121508719730829) (lf 121508719730829)) (lf 68725718491165) (lf 3391803) (lf 5100798006)) (node (node (lf 16040452239) (lf 8707854076080038838292) (lf 16040452239) (lf 16040452239)) (lf 7986798631) (lf 3285391) (lf 129755190755336))) (node (node (node (lf 13624254603) (lf 14967046182) (lf 13624254603) (lf 13624254603)) (node (lf 50033081294923) (lf 115456506396754) (lf 50033081294923) (lf 50033081294923)) (lf 8255135803) (lf 963883583041880142)) (node (node (lf 85771907383428) (lf 122610311397468) (lf 85771907383428) (lf 85771907383428)) (lf 47834326425623) (lf 3178761) (lf 11677466670)) (node (node (lf 1564827) (lf 972888579582279692) (lf 1564827) (lf 1564827)) (lf 1843423) (lf 3342661) (lf 1080987063388209216)) (node (node (lf 12617924756) (lf 1062952873400696868) (lf 12617924756) (lf 12617924756)) (lf 16040960235) (lf 3187075) (lf 909832137485139980)))) (node (node (node (node (lf 9518673074317735018500) (lf 945860935041040404) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 68723570860061) (lf 990900775847247910) (lf 68723570860061) (lf 68723570860061)) (lf 138554573168868) (lf 117658683621400)) (node (node (lf 1171471) (lf 1062954528037240892) (lf 1171471) (lf 1171471)) (lf 59929625468941) (lf 139105067049149) (lf 119856431841296)) (node (node (lf 12550643867) (lf 103358119837704) (lf 12550643867) (lf 12550643867)) (lf 104576584825608357357895706) (lf 3375389) (lf 15033172032)) (node (node (lf 352291) (lf 118757188206612) (lf 352291) (lf 352291)) (lf 13060808272824844976162) (lf 3342675) (lf 122605479125012))) (node (node (node (lf 1409392645) (lf 122606955348004) (lf 1409392645) (lf 1409392645)) (node (lf 1564859) (lf 118759873216572) (lf 1564859) (lf 1564859)) (lf 1974509) (lf 1597516)) (node (node (lf 10805715085) (lf 1004423676739420234) (lf 10805715085) (lf 10805715085)) (lf 16175079631) (lf 2105535) (lf 622616)) (node (node (lf 86322065875085) (lf 129750157590536) (lf 86322065875085) (lf 86322065875085)) (lf 51133398294605) (lf 3309863) (lf 15033172052)) (node (node (lf 129205167022219) (lf 8117477200926966628372) (lf 129205167022219) (lf 129205167022219)) (lf 7047258149) (lf 3473761) (lf 105014769303560))) (node (node (node (lf 108861718642823) (lf 12818743332) (lf 108861718642823) (lf 108861718642823)) (node (lf 47834057990151) (lf 118760812740682) (lf 47834057990151) (lf 47834057990151)) (lf 8121147495) (lf 13086851126)) (node (node (lf 14161191059) (lf 120960776134748) (lf 14161191059) (lf 14161191059)) (lf 6241820755) (lf 8657838145) (lf 123155772080156)) (node (node (lf 8117414157133615939724) (lf 76973598883852) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139103053766813) (lf 3350935) (lf 123151745450038)) (node (node (lf 1974417) (lf 1062930883705405460) (lf 1974417) (lf 1974417)) (lf 135255904018630) (lf 3506545) (lf 860268902083624972))) (node (node (node (lf 1155085) (lf 129757338239014) (lf 1155085) (lf 1155085)) (node (lf 12175256455500821782538) (lf 14496465000) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16980598971) (lf 1008926176385433690)) (node (node (lf 3691192343) (lf 7785480287) (lf 3691192343) (lf 3691192343)) (lf 119311441748167) (lf 3326217) (lf 622646)) (node (node (lf 8191210140627507527822) (lf 909804098328018956) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1843297) (lf 3293511) (lf 981897974504865868)) (node (node (lf 11437512784544503578646) (lf 118760812396580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16040943819) (lf 3441021) (lf 118760074739724)))) (node (node (node (node (lf 1335429) (lf 118757188689940) (lf 1335429) (lf 1335429)) (node (lf 11658900736126696767516) (lf 1062970465587003430) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 7449731119) (lf 107212853313564)) (node (node (lf 11745222795) (lf 945864779774967878) (lf 11745222795) (lf 11745222795)) (lf 43435743043599) (lf 139104127525053) (lf 837748701165731856)) (node (node (lf 12550627467) (lf 909824986230177800) (lf 12550627467) (lf 12550627467)) (lf 120410684874907) (lf 3440927) (lf 13825065036)) (node (node (lf 160531180961796) (lf 945837291111497748) (lf 160531180961796) (lf 160531180961796)) (lf 1876163) (lf 3359067) (lf 122609103093823))) (node (node (node (lf 172037) (lf 122609103093796) (lf 172037) (lf 172037)) (node (lf 11806492703664705601568) (lf 1062952873401057340) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7718199347) (lf 14631067738)) (node (node (lf 1204243) (lf 1062960569982378058) (lf 1204243) (lf 1204243)) (lf 1974417) (lf 1958079) (lf 16107044888)) (node (node (lf 88521223348365) (lf 7453151215494289850380) (lf 88521223348365) (lf 88521223348365)) (lf 53332555767885) (lf 3244331) (lf 123159932829786)) (node (node (lf 1053944578863022218) (lf 972892978165727252) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 958565) (lf 3162467) (lf 122609640030216))) (node (node (node (lf 1188963496369373188) (lf 105015306240038) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1468229559387742214) (lf 1062960569982451786) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16577781975) (lf 102265521111098)) (node (node (lf 14161240211) (lf 129756869156972) (lf 14161240211) (lf 14161240211)) (lf 5704933397) (lf 141304157569248) (lf 1008892084880932892)) (node (node (lf 221199) (lf 7453331359479384997900) (lf 221199) (lf 221199)) (lf 1135030266232520860) (lf 3506497) (lf 8265123232001670463546)) (node (node (lf 11289920813158002606098) (lf 129749620146212) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925227) (lf 3277173) (lf 76972189581324))) (node (node (node (lf 9887580933094851559428) (lf 1004411579963850794) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 981897982089117834) (lf 1062970466124005468) (lf 981897982089117834) (lf 981897982089117834)) (lf 16846119099) (lf 9663873040)) (node (node (lf 5838921751) (lf 76968229961736) (lf 5838921751) (lf 5838921751)) (lf 135804250415255) (lf 3326221) (lf 16107044918)) (node (node (lf 4362346525) (lf 1062968268711362572) (lf 4362346525) (lf 4362346525)) (lf 1585337444088922144) (lf 3342667) (lf 131948912214092)) (node (node (lf 67624059232307) (lf 990907372917112868) (lf 67624059232307) (lf 67624059232307)) (lf 15772246187) (lf 3539327) (lf 1062954524816015372)))) (node (node (node (node (lf 1204363) (lf 105013293416468) (lf 1204363) (lf 1204363)) (node (lf 139100906021021) (lf 8117477217419641045042) (lf 139100906021021) (lf 139100906021021)) (lf 16040911023) (lf 11678277678)) (node (node (lf 13892968591) (lf 1004423676470984774) (lf 13892968591) (lf 13892968591)) (lf 13893198023) (lf 9445872513899808129212) (lf 79172890886160)) (node (node (lf 15944730714125) (lf 1062960569982205960) (lf 15944730714125) (lf 15944730714125)) (lf 9224371956933029675162) (lf 3195173) (lf 16107044940)) (node (node (lf 1315106069256880132) (lf 7305757411287486660628) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1990891) (lf 3490139) (lf 129755190755423))) (node (node (node (lf 1105927) (lf 14967046180) (lf 1105927) (lf 1105927)) (node (lf 1728707) (lf 1062958371496099910) (lf 1728707) (lf 1728707)) (lf 16846315699) (lf 16107462768)) (node (node (lf 5570207763) (lf 118761349439570) (lf 5570207763) (lf 5570207763)) (lf 50033618214931) (lf 8658067569) (lf 5100797976)) (node (node (lf 121508719763613) (lf 76968364376076) (lf 121508719763613) (lf 121508719763613)) (lf 53332555702301) (lf 3277107) (lf 138553498501216)) (node (node (lf 61026049810471) (lf 990910675210174484) (lf 61026049810471) (lf 61026049810471)) (lf 1892455) (lf 3309929) (lf 120959097602056))) (node (node (node (lf 5033517067) (lf 122609103093798) (lf 5033517067) (lf 5033517067)) (node (lf 8486466157489704943750) (lf 1062968273408983122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1693423836756623476) (lf 117660831105100)) (node (node (lf 10182981044251920580612) (lf 14967046260) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 64327672045589) (lf 3260675) (lf 7896134290838605381660)) (node (node (lf 1319055) (lf 846753702739410956) (lf 1319055) (lf 1319055)) (lf 794719) (lf 3195205) (lf 8053686336)) (node (node (lf 1548467) (lf 891816085010481188) (lf 1548467) (lf 1548467)) (lf 7449960491) (lf 3424633) (lf 860285394758287372))) (node (node (node (lf 86321394720907) (lf 1062954526829281322) (lf 86321394720907) (lf 86321394720907)) (lf 6241755211) (lf 70926889558077) (lf 85771570872336)) (node (node (lf 13745439023113) (lf 990868890009567240) (lf 13745439023113) (lf 13745439023113)) (lf 15101272279) (lf 3522833) (lf 123157785346106)) (node (node (lf 6509830169) (lf 990868891620835340) (lf 6509830169) (lf 6509830169)) (lf 17248821465) (lf 3359055) (lf 1135020364117213262)) (node (node (lf 138001260109979) (lf 14496366628) (lf 138001260109979) (lf 138001260109979)) (lf 110016824881924623630630988) (lf 837759150552727568) (lf 122605478903828))))) (node (node (node (node (node (lf 155653) (lf 891794096455729172) (lf 155653) (lf 155653)) (node (lf 1548349) (lf 129749620686884) (lf 1548349) (lf 1548349)) (lf 131957302051044) (lf 10939367448)) (node (node (lf 85771571798154) (lf 118760075051058) (lf 85771571798154) (lf 85771571798154)) (lf 7315628109) (lf 114852675792889672658288700) (lf 9664299024)) (node (node (lf 6107389979) (lf 118757188075528) (lf 6107389979) (lf 6107389979)) (lf 67626206978123) (lf 3326229) (lf 13825065024)) (node (node (lf 123156108116112) (lf 846758097832935444) (lf 123156108116112) (lf 123156108116112)) (lf 876647) (lf 3162451) (lf 1135030259721961556))) (node (node (node (lf 1089541) (lf 12818104356) (lf 1089541) (lf 1089541)) (node (lf 516155) (lf 972892980850081852) (lf 516155) (lf 516155)) (lf 1657395039200723052) (lf 1335360)) (node (node (lf 1224996691971784716) (lf 118760813355082) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 1843407) (lf 2105591) (lf 85766202163224)) (node (node (lf 33537050976269) (lf 14496464904) (lf 33537050976269) (lf 33537050976269)) (lf 53332555817037) (lf 3162407) (lf 138552290541646)) (node (node (lf 10994736874783047434250) (lf 846758100785922068) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7315726437) (lf 3375457) (lf 12818087944))) (node (node (node (lf 4765048839) (lf 129755190755364) (lf 4765048839) (lf 4765048839)) (node (lf 178127595274244) (lf 990910678834053194) (lf 178127595274244) (lf 178127595274244)) (lf 13724918087124272316500) (lf 16913031292)) (node (node (lf 10134659219) (lf 1062972121699680338) (lf 10134659219) (lf 10134659219)) (lf 1089988771729391762) (lf 8658034753) (lf 10469605404)) (node (node (lf 6936696433977169445004) (lf 1062926485121433612) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105181121531399715726983244) (lf 3277117) (lf 5637668918)) (node (node (lf 1071961176664260750) (lf 990873289667346452) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6912794663) (lf 3375473) (lf 129749620613128))) (node (node (node (lf 13624270987) (lf 120959097602086) (lf 13624270987) (lf 13624270987)) (node (lf 58829979623499) (lf 1062964968565866578) (lf 58829979623499) (lf 58829979623499)) (lf 16980599027) (lf 131954482479188)) (node (node (lf 1237015) (lf 129755190755432) (lf 1237015) (lf 1237015)) (lf 12618104422856248672326) (lf 3211529) (lf 123156980039726)) (node (node (lf 1826971) (lf 8117477196528920117260) (lf 1826971) (lf 1826971)) (lf 1827035) (lf 3162439) (lf 123153356161088)) (node (node (lf 30239992635415) (lf 103361878130724) (lf 30239992635415) (lf 30239992635415)) (lf 16846266603) (lf 3219847) (lf 909804096918732812)))) (node (node (node (node (lf 1106053) (lf 945837291984273428) (lf 1106053) (lf 1106053)) (node (lf 68723839311901) (lf 1062958370958917670) (lf 68723839311901) (lf 68723839311901)) (lf 7584211023) (lf 117660831105048)) (node (node (lf 3154255887) (lf 105015977869372) (lf 3154255887) (lf 3154255887)) (lf 12249124504285601153036) (lf 141304224653533) (lf 123154966773776)) (node (node (lf 14698127515) (lf 14495809544) (lf 14698127515) (lf 14698127515)) (lf 121510733439179) (lf 3490077) (lf 16107044928)) (node (node (lf 417827) (lf 81370840072212) (lf 417827) (lf 417827)) (lf 1892581) (lf 3424599) (lf 14965792804))) (node (node (node (lf 2483134469) (lf 105015306240036) (lf 2483134469) (lf 2483134469)) (node (lf 1564847) (lf 990895279094595644) (lf 1564847) (lf 1564847)) (lf 1990771) (lf 13825761358)) (node (node (lf 10805715085) (lf 111057654333503) (lf 10805715085) (lf 10805715085)) (lf 16174932113) (lf 2056439) (lf 13825064984)) (node (node (lf 121506572230805) (lf 666609713080860684) (lf 121506572230805) (lf 121506572230805)) (lf 68725718605909) (lf 3326247) (lf 16107044948)) (node (node (lf 837765199679471754) (lf 909808495569223700) (lf 837765199679471754) (lf 837765199679471754)) (lf 7852630117) (lf 3490145) (lf 105015306240008))) (node (node (node (lf 13745036271621) (lf 7785406500) (lf 13745036271621) (lf 13745036271621)) (node (lf 1468229559387799623) (lf 990902975675990090) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 8121147479) (lf 119859854393398)) (node (node (lf 12013723795) (lf 120960775348316) (lf 12013723795) (lf 12013723795)) (lf 64327672045651) (lf 17249050865) (lf 131951865233436)) (node (node (lf 8117414155484147122316) (lf 972870987395973132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139103322218653) (lf 3408193) (lf 102260219052090)) (node (node (lf 16107552912) (lf 103358119854116) (lf 16107552912) (lf 16107552912)) (lf 66528037642343) (lf 3539313) (lf 666609717040283660))) (node (node (node (lf 15944059559947) (lf 12818743334) (lf 15944059559947) (lf 15944059559947)) (node (lf 12175328513094859710474) (lf 129756868542572) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16846315707) (lf 1080983770423492698)) (node (node (lf 5838675991) (lf 129755190820972) (lf 5838675991) (lf 5838675991)) (lf 135804250415315) (lf 3178765) (lf 688182)) (node (node (lf 1318945) (lf 972892977628856332) (lf 1318945) (lf 1318945)) (lf 1585337444088922204) (lf 3342663) (lf 117653516222540)) (node (node (lf 11437512784544503480342) (lf 990902974870536228) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16040943787) (lf 3359103) (lf 118756651819020)))) (node (node (node (node (lf 1597573) (lf 990896931314827284) (lf 1597573) (lf 1597573)) (node (lf 1423205656064114716) (lf 129749620686886) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 16175194319) (lf 927848736091652124)) (node (node (lf 13892706443) (lf 1004418178912763974) (lf 13892706443) (lf 13892706443)) (lf 12322848423038629232654) (lf 1153060609606910172) (lf 79170474868752)) (node (node (lf 14698373275) (lf 1062947375842476040) (lf 14698373275) (lf 14698373275)) (lf 138003407855771) (lf 3490079) (lf 688204)) (node (node (lf 160535408844834) (lf 118757188222996) (lf 160535408844834) (lf 160535408844834)) (lf 1876131) (lf 3391835) (lf 122609640030271))) (node (node (node (lf 303109) (lf 115461539381284) (lf 303109) (lf 303109)) (node (lf 1441222253865320480) (lf 8707809067571555745862) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16577880275) (lf 14631329882)) (node (node (lf 1543675923) (lf 111063493148746) (lf 1543675923) (lf 1543675923)) (lf 16175079569) (lf 9445859000902036996286) (lf 16912449560)) (node (node (lf 121506840682645) (lf 972858892767887372) (lf 121506840682645) (lf 121506840682645)) (lf 68725987057749) (lf 3522863) (lf 138553095848026)) (node (node (lf 8633913991695749628042) (lf 8117513229723985657876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7852564517) (lf 3309923) (lf 14497079304))) (node (node (node (lf 1812045835) (lf 105015977410598) (lf 1812045835) (lf 1812045835)) (node (lf 14430101703) (lf 111058459885642) (lf 14430101703) (lf 14430101703)) (lf 135805928259798) (lf 1135014320964337722)) (node (node (lf 14161436819) (lf 129756868477023) (lf 14161436819) (lf 14161436819)) (lf 64327135158293) (lf 3162371) (lf 85767544733724)) (node (node (lf 86441664369572614215221262) (lf 7748479264659274694668) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 138553297944732) (lf 3522881) (lf 981886981401952314)) (node (node (lf 11289920815357025861650) (lf 118758664650788) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7315742795) (lf 3309941) (lf 105012756004876))) (node (node (node (lf 81000833945388945089052676) (lf 1004418177033715754) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053955576127045770) (lf 129750157590632) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2072701) (lf 79169132363792)) (node (node (lf 14429642899) (lf 846753699786227720) (lf 14429642899) (lf 14429642899)) (lf 135804116164807) (lf 3375377) (lf 12482773050)) (node (node (lf 6509830173) (lf 118756651991052) (lf 6509830173) (lf 6509830173)) (lf 15101305049) (lf 3391821) (lf 1008926169741606988)) (node (node (lf 94905178124558541550600218) (lf 1062964968028782628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1941613) (lf 13086670883) (lf 1062926485121916940)))) (node (node (node (node (lf 1335435) (lf 1062930883168428052) (lf 1335435) (lf 1335435)) (node (lf 16980091037) (lf 909824988243640370) (lf 16980091037) (lf 16980091037)) (lf 16040714415) (lf 1335350)) (node (node (lf 1187857) (lf 108858631249990) (lf 1187857) (lf 1187857)) (lf 16040714443) (lf 1139548160517701820) (lf 927820693713305616)) (node (node (lf 33537051025421) (lf 111058459639816) (lf 33537051025421) (lf 33537051025421)) (lf 9224371956933029609626) (lf 3227941) (lf 983116)) (node (node (lf 10847144907794593103878) (lf 7453331363877431509012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1925315) (lf 3539291) (lf 105012755791880))) (node (node (node (lf 1006706695) (lf 120959097602084) (lf 1006706695) (lf 1006706695)) (node (lf 6778691661) (lf 972892981789605962) (lf 6778691661) (lf 6778691661)) (lf 16309182643) (lf 16107724912)) (node (node (lf 5570224147) (lf 1004423677276291154) (lf 5570224147) (lf 5570224147)) (lf 12470512453668972429395) (lf 8658067553) (lf 123151745286168)) (node (node (lf 103914386137229) (lf 846753699786424332) (lf 103914386137229) (lf 103914386137229)) (lf 68725718556749) (lf 3309875) (lf 16107110512)) (node (node (lf 11142328850567594852390) (lf 118757188763668) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 7047274567) (lf 3342697) (lf 120952655151112))) (node (node (node (lf 9597722763) (lf 115461539381286) (lf 9597722763) (lf 9597722763)) (node (lf 1777863) (lf 118761349611602) (lf 1777863) (lf 1777863)) (lf 1693423836756623464) (lf 131954482479180)) (node (node (lf 10182981046450943836164) (lf 120959097700444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 7852433429) (lf 3285391) (lf 981870486714220572)) (node (node (lf 1826977) (lf 8707709956493916209164) (lf 1826977) (lf 1826977)) (lf 778331) (lf 3227973) (lf 113255335444544)) (node (node (lf 1466517) (lf 118759872757796) (lf 1466517) (lf 1466517)) (lf 8255266891) (lf 3449251) (lf 801717705861644300))) (node (node (node (lf 86321394720901) (lf 1062972119015325738) (lf 86321394720901) (lf 86321394720901)) (lf 7315497035) (lf 68727329366109) (lf 702640711002193936)) (node (node (lf 1261025489527685140) (lf 1062926485121237000) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 15034163414) (lf 3178773) (lf 131953878499386)) (node (node (lf 4362346513) (lf 1062926485121990668) (lf 4362346513) (lf 4362346513)) (lf 15101272225) (lf 3408207) (lf 8265105228598277226574)) (node (node (lf 7010609527555859234970) (lf 129756868476964) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13429788193594314408036) (lf 107212048007184) (lf 105013292875796))))) (node (node (node (node (node (lf 155655) (lf 909808494965243924) (lf 155655) (lf 155655)) (node (lf 35738222026781) (lf 7785480228) (lf 35738222026781) (lf 35738222026781)) (lf 138554573168874) (lf 13086851096)) (node (node (lf 85771370446980) (lf 118760075132988) (lf 85771370446980) (lf 85771370446980)) (lf 6241755149) (lf 139105067180253) (lf 113259361976336)) (node (node (lf 10537361555) (lf 1062930883167813640) (lf 10537361555) (lf 10537361555)) (lf 51133398212635) (lf 3424537) (lf 688192)) (node (node (lf 303139) (lf 891794094777729044) (lf 303139) (lf 303139)) (lf 942183) (lf 3277139) (lf 1080987063925211232))) (node (node (node (lf 2483101701) (lf 14965588004) (lf 2483101701) (lf 2483101701)) (node (lf 516151) (lf 8117513251714218213436) (lf 516151) (lf 516151)) (lf 1657395039200723048) (lf 1597504)) (node (node (lf 9731956877) (lf 118760812568650) (lf 9731956877) (lf 9731956877)) (lf 1974479) (lf 2105583) (lf 1008892084880637976)) (node (node (lf 85837127663781805736280084) (lf 1062970465587003400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68725987057755) (lf 3211559) (lf 14362001492)) (node (node (lf 10994736881380117200906) (lf 8707709960891962720276) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 7852597349) (lf 3408225) (lf 6375637000))) (node (node (node (lf 13355835527) (lf 129749620613156) (lf 13355835527) (lf 13355835527)) (node (lf 1459221260487196676) (lf 118760812642378) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 13724936101522781798484) (lf 107214061273134)) (node (node (lf 10403094675) (lf 115461539659858) (lf 10403094675) (lf 10403094675)) (lf 1089990970752647314) (lf 8657969249) (lf 113260167282716)) (node (node (lf 8117288054694580748428) (lf 76973598867468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139103322218715) (lf 3309885) (lf 123151745286198)) (node (node (lf 1433745) (lf 1062930883168501780) (lf 1433745) (lf 1433745)) (lf 16040911047) (lf 3457393) (lf 12818743304))) (node (node (node (lf 13624369291) (lf 12818645030) (lf 13624369291) (lf 13624369291)) (node (lf 58829979639883) (lf 1062970472834891868) (lf 58829979639883) (lf 58829979639883)) (lf 16980599019) (lf 138551552344148)) (node (node (lf 1677910035) (lf 129749620686943) (lf 1677910035) (lf 1677910035)) (lf 12618104422856248672278) (lf 3227913) (lf 12482723894)) (node (node (lf 1237135) (lf 909804097522712588) (lf 1237135) (lf 1237135)) (lf 1827031) (lf 3211591) (lf 131949449314368)) (node (node (lf 65424633258023) (lf 1062958370958917668) (lf 65424633258023) (lf 65424633258023)) (lf 15906726091) (lf 3391869) (lf 945860934504169484)))) (node (node (node (node (lf 1138821) (lf 1004418175557320724) (lf 1138821) (lf 1138821)) (node (lf 1423172670715281436) (lf 115456506216486) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 7584210991) (lf 10940022812)) (node (node (lf 5301739535) (lf 909835982755938374) (lf 5301739535) (lf 5301739535)) (lf 1695823) (lf 141304224653501) (lf 138548129792016)) (node (node (lf 12550627475) (lf 129749620129800) (lf 12550627475) (lf 12550627475)) (lf 138003542139083) (lf 3522845) (lf 983104)) (node (node (lf 1400995) (lf 1062930883167944724) (lf 1400995) (lf 1400995)) (lf 1925349) (lf 3473751) (lf 12818571300))) (node (node (node (lf 106501) (lf 105015977410596) (lf 106501) (lf 106501)) (node (lf 1441187619047702560) (lf 8707854098070271393852) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7852679251) (lf 13826023502)) (node (node (lf 1187981) (lf 111063493050442) (lf 1187981) (lf 1187981)) (lf 1974497) (lf 2056431) (lf 688152)) (node (node (lf 103914386186381) (lf 666609713215078412) (lf 103914386186381) (lf 103914386186381)) (lf 51133398294557) (lf 3162411) (lf 983124)) (node (node (lf 1053944579064422562) (lf 8707773011286746021908) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 893029) (lf 3514795) (lf 105015977410568))) (node (node (node (lf 9739988966106397196292) (lf 14966226980) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1468220762757849094) (lf 8707854105766852788298) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 8121147447) (lf 123158389325878)) (node (node (lf 14161207443) (lf 14497079400) (lf 14161207443) (lf 14161207443)) (lf 51132995624981) (lf 17249050849) (lf 10469965852)) (node (node (lf 8117414157133615890572) (lf 972875385442549772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 138553499295962) (lf 3440961) (lf 927843783457488954)) (node (node (lf 1466419) (lf 108856349081636) (lf 1466419) (lf 1466419)) (lf 1621357445551800420) (lf 3178869) (lf 1004384090159480844))) (node (node (node (lf 42333143965709) (lf 14966226982) (lf 42333143965709) (lf 42333143965709)) (node (lf 12175328519691929477130) (lf 1062970465587101788) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 16846250203) (lf 1135026965952036954)) (node (node (lf 3691175955) (lf 129757338304620) (lf 3691175955) (lf 3691175955)) (lf 119311441748119) (lf 3244301) (lf 14362001462)) (node (node (lf 2214830105) (lf 8117513225325939146764) (lf 2214830105) (lf 2214830105)) (lf 1585320401457348640) (lf 3162443) (lf 119852807913548)) (node (node (lf 1531963) (lf 1062960569982205988) (lf 1531963) (lf 1531963)) (lf 16846250187) (lf 3383707) (lf 990868890211549196)))) (node (node (node (node (lf 1138823) (lf 990873288258060308) (lf 1138823) (lf 1138823)) (node (lf 12685107357) (lf 129750157590566) (lf 12685107357) (lf 12685107357)) (lf 16175194287) (lf 107212853379100)) (node (node (lf 11745222791) (lf 118760544133190) (lf 11745222791) (lf 11745222791)) (lf 12322920488879339945998) (lf 1153060609606910140) (lf 1008885487811166224)) (node (node (lf 8043618171440365453450) (lf 1062952873400696840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 9224371956933029675210) (lf 3522847) (lf 14362001484)) (node (node (lf 1315106069256880132) (lf 1062930883167961108) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1925351) (lf 3440987) (lf 14497079391))) (node (node (node (lf 10000375941) (lf 122609640030244) (lf 10000375941) (lf 10000375941)) (node (lf 1630403) (lf 8707854103567829532742) (lf 1630403) (lf 1630403)) (lf 16577880243) (lf 15033720928)) (node (node (lf 1812111379) (lf 122609103437898) (lf 1812111379) (lf 1812111379)) (lf 131956429406352) (lf 2105473) (lf 102258876825624)) (node (node (lf 103914654638221) (lf 666609717644263436) (lf 103914654638221) (lf 103914654638221)) (lf 53332555767837) (lf 3162419) (lf 131956428636256)) (node (node (lf 1433647) (lf 945837292588253204) (lf 1433647) (lf 1433647)) (lf 827429) (lf 3342691) (lf 14496292872))) (node (node (node (lf 2885787659) (lf 108864469516326) (lf 2885787659) (lf 2885787659)) (node (lf 13893165191) (lf 1062960570519355466) (lf 13893165191) (lf 13893165191)) (lf 66528440393833) (lf 113262784528460)) (node (node (lf 1220629) (lf 14497079412) (lf 1220629) (lf 1220629)) (lf 7852499029) (lf 3187075) (lf 981870486714155036)) (node (node (lf 1319067) (lf 972880883000770572) (lf 1319067) (lf 1319067)) (lf 138553499295900) (lf 3547567) (lf 5637767232)) (node (node (lf 16308986035) (lf 118759201587236) (lf 16308986035) (lf 16308986035)) (lf 7315742763) (lf 3342709) (lf 860280996711710732))) (node (node (node (lf 9887797105876965343236) (lf 118760074985514) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1053962173196812426) (lf 68727732084845) (lf 79170474541072)) (node (node (lf 14429642887) (lf 909804095508938760) (lf 14429642887) (lf 14429642887)) (lf 135804116066455) (lf 3457297) (lf 12482871354)) (node (node (lf 2214797329) (lf 990868890815528972) (lf 2214797329) (lf 2214797329)) (lf 123709890961569) (lf 3440973) (lf 123153356161100)) (node (node (lf 102816351084699) (lf 115456506216484) (lf 102816351084699) (lf 102816351084699)) (lf 62129722712141) (lf 10939924496) (lf 105012756643852)))) (node (node (node (node (lf 1597579) (lf 1062972117538930708) (lf 1597579) (lf 1597579)) (node (lf 138551150198940) (lf 8117477222917199183932) (lf 138551150198940) (lf 138551150198940)) (lf 8855513644349823500462) (lf 1597494)) (node (node (lf 9346855575561) (lf 1062958370959122502) (lf 9346855575561) (lf 9346855575561)) (lf 13893197967) (lf 1153060608667254972) (lf 963849490866536464)) (node (node (lf 18143888187405) (lf 990907372917112840) (lf 18143888187405) (lf 18143888187405)) (lf 9224371956382669815962) (lf 3260709) (lf 16912449612)) (node (node (lf 10847144912192639614982) (lf 7748479269057321205780) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1925283) (lf 3244381) (lf 76972189384712))) (node (node (node (lf 2617319431) (lf 120952655151140) (lf 2617319431) (lf 2617319431)) (node (lf 178127595274316) (lf 8117513259410799607882) (lf 178127595274316) (lf 178127595274316)) (lf 66528306159701) (lf 1335416)) (node (node (lf 3422773267) (lf 115461539561554) (lf 3422773267) (lf 3422773267)) (lf 12470512453668838203410) (lf 8658067521) (lf 123151745450008)) (node (node (lf 121506572181645) (lf 945832893064970252) (lf 121506572181645) (lf 121506572181645)) (lf 51132995575837) (lf 3424567) (lf 138554572243056)) (node (node (lf 11745452175) (lf 1062968269248233492) (lf 11745452175) (lf 11745452175)) (lf 7047274535) (lf 3178861) (lf 12818645000))) (node (node (node (lf 10403029131) (lf 122609640030246) (lf 10403029131) (lf 10403029131)) (node (lf 1769670) (lf 990907373722501202) (lf 1769670) (lf 1769670)) (lf 8389615675) (lf 138551552344140)) (node (node (lf 10537312403) (lf 1062970465587028060) (lf 10537312403) (lf 10537312403)) (lf 1761367) (lf 3318163) (lf 1008892084881096732)) (node (node (lf 1269911) (lf 846753703544717324) (lf 1269911) (lf 1269911)) (lf 778327) (lf 3260741) (lf 123151745450048)) (node (node (lf 12685041813) (lf 990895278289027108) (lf 12685041813) (lf 12685041813)) (lf 8255266859) (lf 3506553) (lf 860290892316508172))) (node (node (node (lf 702640716170477700) (lf 105014769909802) (lf 702640716170477700) (lf 702640716170477700)) (lf 5167996941) (lf 68727329366077) (lf 702640712344371216)) (node (node (lf 1261025489527685128) (lf 81366276538376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1794139) (lf 3195157) (lf 12483231802)) (node (node (lf 6509830161) (lf 76973599424524) (lf 6509830161) (lf 6509830161)) (lf 9445746397716005191840) (lf 3457359) (lf 8265123242996786741326)) (node (node (lf 9224227824150620029098) (lf 14496464932) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13429734148749317144652) (lf 927848735286345744) (lf 122605478920212))))) (node (node (node (node (node (lf 155659) (lf 1004413777510744084) (lf 155659) (lf 155659)) (node (lf 68723839311931) (lf 129750157590564) (lf 68723839311931) (lf 68723839311931)) (lf 138554371817700) (lf 113262784528408)) (node (node (lf 85771571798148) (lf 105015977771068) (lf 85771571798148) (lf 85771571798148)) (lf 7315496973) (lf 139105067180221) (lf 9664364560)) (node (node (lf 10537361547) (lf 81371645247496) (lf 10537361547) (lf 10537361547)) (lf 104576584825608357357961242) (lf 3490073) (lf 14630469696)) (node (node (lf 319523) (lf 945837291111481364) (lf 319523) (lf 319523)) (lf 942187) (lf 3293523) (lf 12818571272))) (node (node (node (lf 73733) (lf 105014769303588) (lf 73733) (lf 73733)) (node (lf 516143) (lf 945859282820808764) (lf 516143) (lf 516143)) (lf 17248952557) (lf 1335372)) (node (node (lf 1187983) (lf 990902975072010314) (lf 1187983) (lf 1187983)) (lf 1695889) (lf 2105567) (lf 524312)) (node (node (lf 85837127663781805736280076) (lf 120954064437256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 53332555816989) (lf 3227943) (lf 14630469716)) (node (node (lf 129205167055019) (lf 8707754996888236507156) (lf 129205167055019) (lf 129205167055019)) (lf 860261) (lf 3440993) (lf 14965571592))) (node (node (node (lf 13355901063) (lf 129757338239012) (lf 13355901063) (lf 13355901063)) (node (lf 1630279) (lf 1062968272872112202) (lf 1630279) (lf 1630279)) (lf 8121147507) (lf 102265520603190)) (node (node (lf 12013707411) (lf 122609640308818) (lf 12013707411) (lf 12013707411)) (lf 8929206034056095482002) (lf 8657969217) (lf 10469670940)) (node (node (lf 8117414157133615939732) (lf 990868890009780236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 123709890977949) (lf 3326269) (lf 117653516156982)) (node (node (lf 1974447) (lf 81371645935636) (lf 1974447) (lf 1974447)) (lf 16577781959) (lf 3482023) (lf 7785406472))) (node (node (node (lf 13624500363) (lf 129755190755366) (lf 13624500363) (lf 13624500363)) (node (lf 12175328519692063703115) (lf 120960775520348) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 16980599003) (lf 1080981571400237142)) (node (node (lf 1677910023) (lf 12818743400) (lf 1677910023) (lf 1677910023)) (lf 12618104422856248573974) (lf 3293449) (lf 524342)) (node (node (lf 1564815) (lf 8707773006888699510796) (lf 1564815) (lf 1564815)) (lf 1827023) (lf 3227975) (lf 113255335444556)) (node (node (lf 11437512784544503578662) (lf 945866977925742628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15906726059) (lf 3416479) (lf 945832893937762316)))) (node (node (node (node (lf 1204357) (lf 118760074805268) (lf 1204357) (lf 1204357)) (node (lf 1423205656265465914) (lf 14496464934) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 7449960527) (lf 13087506460)) (node (node (lf 5301985295) (lf 1004413780866187334) (lf 5301985295) (lf 5301985295)) (lf 61028197556295) (lf 141304224522429) (lf 79170474786832)) (node (node (lf 14698111123) (lf 909820588183601160) (lf 14698111123) (lf 14698111123)) (lf 121510733373595) (lf 3359007) (lf 16912449600)) (node (node (lf 1466531) (lf 81371645378580) (lf 1466531) (lf 1466531)) (lf 1990885) (lf 3490135) (lf 12818571302))) (node (node (node (lf 2483200005) (lf 111063492804644) (lf 2483200005) (lf 2483200005)) (node (lf 1441222253865320508) (lf 990895279899902012) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 7852679219) (lf 1597524)) (node (node (lf 1319057) (lf 111057654505546) (lf 1319057) (lf 1319057)) (lf 1843345) (lf 2056383) (lf 15033171992)) (node (node (lf 121506572230797) (lf 6936642381429482881036) (lf 121506572230797) (lf 121506572230797)) (lf 51133398229021) (lf 3195179) (lf 16912449620)) (node (node (lf 1053937981793255562) (lf 909808496374530068) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 7315693605) (lf 3539297) (lf 122609103093768))) (node (node (node (lf 1188959098322862084) (lf 105014769303590) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1468229558850871302) (lf 990902976481296458) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 7986667575) (lf 102265520652346)) (node (node (lf 12013756563) (lf 14967046248) (lf 12013756563) (lf 12013756563)) (lf 7852433491) (lf 17248952545) (lf 837755298235498524)) (node (node (lf 221207) (lf 8117369110137863028748) (lf 221207) (lf 221207)) (lf 123160135155868) (lf 3473729) (lf 1135009369000935482)) (node (node (lf 11289920815357227327522) (lf 14495825956) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1621361843598311524) (lf 3228021) (lf 105012755988492))) (node (node (node (lf 42333143932933) (lf 860290894329774122) (lf 42333143932933) (lf 42333143932933)) (node (lf 1053962173398212802) (lf 120954064535644) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846250171) (lf 702640708586242064)) (node (node (lf 5838659603) (lf 666609712007053320) (lf 5838659603) (lf 5838659603)) (lf 119311441649815) (lf 3293453) (lf 15033172022)) (node (node (lf 2214830097) (lf 990910674673303564) (lf 2214830097) (lf 2214830097)) (lf 12987084341976450695200) (lf 3244363) (lf 123151745450060)) (node (node (lf 33539064487979) (lf 111058459639844) (lf 33539064487979) (lf 33539064487979)) (lf 16846250155) (lf 3506559) (lf 105012756545548)))) (node (node (node (node (lf 1597575) (lf 1004423673115541524) (lf 1597575) (lf 1597575)) (node (lf 16980091067) (lf 8117477213021594533930) (lf 16980091067) (lf 16980091067)) (lf 16040943791) (lf 1135014318951071772)) (node (node (lf 13892706439) (lf 990900776048754758) (lf 13892706439) (lf 13892706439)) (lf 12322920488879339913230) (lf 1153060609606779068) (lf 79170474967056)) (node (node (lf 1286173) (lf 103361878130696) (lf 1286173) (lf 1286173)) (lf 8191345281055680184474) (lf 3178789) (lf 15033172044)) (node (node (lf 1315106069256880132) (lf 81371645394964) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1892547) (lf 3473755) (lf 12818645087))) (node (node (node (lf 9933258885) (lf 14497079332) (lf 9933258885) (lf 9933258885)) (node (lf 1663171) (lf 990900777458040902) (lf 1663171) (lf 1663171)) (lf 16846315731) (lf 15033983072)) (node (node (lf 3422724115) (lf 118761350226002) (lf 3422724115) (lf 3422724115)) (lf 50033618231379) (lf 8658067577) (lf 1008908577555300376)) (node (node (lf 121506840682637) (lf 8707529812508821061644) (lf 121506840682637) (lf 121506840682637)) (lf 68725987057741) (lf 3227955) (lf 15033368672)) (node (node (lf 25841409253391) (lf 945837293393559572) (lf 25841409253391) (lf 25841409253391)) (lf 1933541) (lf 3211625) (lf 14967046152))) (node (node (node (lf 5033271307) (lf 111063492804646) (lf 5033271307) (lf 5033271307)) (node (lf 15503909063) (lf 990910679370924114) (lf 15503909063) (lf 15503909063)) (lf 70926621122665) (lf 13086916684)) (node (node (lf 46731190542357) (lf 14496464991) (lf 46731190542357) (lf 46731190542357)) (lf 6241820693) (lf 3219847) (lf 1008892084881031196)) (node (node (lf 1319063) (lf 8117414146134136815628) (lf 1319063) (lf 1319063)) (lf 1826911) (lf 3178821) (lf 123151745384512)) (node (node (lf 1089973376418857106) (lf 1062947375842476068) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7449960523) (lf 3252619) (lf 765688908842614796))) (node (node (node (lf 9887797112474035109892) (lf 105014769811498) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 8634058124478159274122) (lf 70926889558125) (lf 1008885487810838544)) (node (node (lf 117657878806662) (lf 118756651139080) (lf 117657878806662) (lf 117657878806662)) (lf 8191327264458147414166) (lf 3490065) (lf 12482936890)) (node (node (lf 4362346521) (lf 8707854071681992327180) (lf 4362346521) (lf 4362346521)) (lf 17248821469) (lf 3457357) (lf 131949449314380)) (node (node (lf 138001260109995) (lf 120960775323684) (lf 138001260109995) (lf 138001260109995)) (lf 68727060930637) (lf 13087408144) (lf 105013292859412)))) (node (node (node (node (lf 1597587) (lf 105013293514772) (lf 1597587) (lf 1597587)) (node (lf 1564735) (lf 909830485801779260) (lf 1564735) (lf 1564735)) (lf 1974385) (lf 12483584058)) (node (node (lf 18143082815497) (lf 108859436556358) (lf 18143082815497) (lf 18143082815497)) (lf 16040714439) (lf 115457138689183988937637950) (lf 1134986279256752144)) (node (node (lf 33537319477261) (lf 115456506216456) (lf 33537319477261) (lf 33537319477261)) (lf 1810525) (lf 3309861) (lf 13825114190)) (node (node (lf 1400875) (lf 972880883537641492) (lf 1400875) (lf 1400875)) (lf 1990851) (lf 3277149) (lf 105013292728328))) (node (node (node (lf 4764803079) (lf 122610311200804) (lf 4764803079) (lf 4764803079)) (node (lf 178126521466884) (lf 945866979402203210) (lf 178126521466884) (lf 178126521466884)) (lf 68727597867093) (lf 1597560)) (node (node (lf 5570256915) (lf 115455701016658) (lf 5570256915) (lf 5570256915)) (lf 1089990970954113218) (lf 8658034801) (lf 138546787287064)) (node (node (lf 121508719730837) (lf 118756651335692) (lf 121508719730837) (lf 121508719730837)) (lf 68725718556701) (lf 3506487) (lf 102258876825654)) (node (node (lf 16040452267) (lf 118757188861972) (lf 16040452267) (lf 16040452267)) (lf 7449927719) (lf 3244397) (lf 6980100104))) (node (node (node (lf 11476770955) (lf 14497079334) (lf 11476770955) (lf 11476770955)) (node (lf 1663051) (lf 990907374527807570) (lf 1663051) (lf 1663051)) (lf 8255266907) (lf 113262784577614)) (node (node (lf 10537312389) (lf 120959097798748) (lf 10537312389) (lf 10537312389)) (lf 65426781003847) (lf 3350935) (lf 8265123215508996046876)) (node (node (lf 1269903) (lf 7748542315054057996300) (lf 1269903) (lf 1269903)) (lf 778319) (lf 3293509) (lf 8053751872)) (node (node (lf 1548437) (lf 103361072824356) (lf 1548437) (lf 1548437)) (lf 7181262891) (lf 3539321) (lf 846753702135431180))) (node (node (node (lf 702640716170477700) (lf 122606955954218) (lf 702640716170477700) (lf 702640716170477700)) (lf 51132458688525) (lf 68727329235005) (lf 102264245534736)) (node (node (lf 3959660571) (lf 846758097832804360) (lf 3959660571) (lf 3959660571)) (lf 51133398278219) (lf 3277077) (lf 138550948364346)) (node (node (lf 6510092321) (lf 1062926485658894348) (lf 6510092321) (lf 6510092321)) (lf 843877) (lf 3490127) (lf 1008926169741606996)) (node (node (lf 9224227824150620029082) (lf 1062970465587003428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13429788191944845590604) (lf 1335320) (lf 1004396185324437524))))))
set_option maxRecDepth 524288 in
private def p14265 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x119c1a2849883e7022c20681f289e713cc0514ae387ce06b2570c57f0b6517c620684c70be12b7e290856095bb11841308308863b11c418e4ad181ae03ea559c03500fd17b611885ed014517c62f885918b96108a284c5910a112a7607580fc9533042c18d496795822a441ff45f182e217be26382308bdb13dc2a845eb82fe179e26482310bcb15440aa8370884b171421245e180c202122e5c5530b95176e28385508baf05542e444f38af213ca2c2c5850ab917062e085a489f3054c2d941f38146108c27c85ca833f067c0f945d1804a2a621b7c4c106dd0a261d582888b8f0d6c56845ad850e2aca2d0c02712cd16661d98194832f06140cb455580622a720c8c185032108ce1108232834b06240d241a38312068a0f5c22503d506760c3819c8337061c0cd41e7844a079a0ddc227037506860c481a083a7062c0e941cf8316073a117c221045d08b6110822c86130d6c184429586be0a52288c5550a21154e2aa85528a67155429944f98aaa13e20a9c5ad02a5142e2d6850a8aff16b42bf45498b5a166227bc5ad09ed141e2d685068a8f15242a345218a921482278c54909e113a62a484e889df168427745878b42161a2e2c5c70b8915f62e3857c8b17176c2c545c18bce17922c9c5e70b2515ce2f385728a83179c2a045b18bda16c226cc5ed09b116462f685908af317b42bc45b58b8217422cfc5c10b3d150e2e085428b3b175c2ce456f8bae15ba276c5d709d90e262f0838889a7178426945838bc2160a24fc5f1093d16ce2f7849e8b6317ac24f43898b620e2228ac5b50711144e2d9838882a7144c0a945118a2a054a287c51102a5136628781528013136400444d389a600220f9c22303e50c1e1ad830685c70d7417142e586ba0b92173c35d05cd0a4e1af8292852f0d7c14b4adb86b20dba1b5c35906d50db61ac836c95ab05fc56a4acf84522b3a55ec22915792b1611c8ac4829b13240a6405987be0162551c23715452a9611b8aa4955310ec5544a9f846e2a7a560c3af033129d61a48a74838708ac0e142a186ce0a820d5c18d035506be0c681ae835b06340d6431586c60c5213bc23704ed09c611b827084df08dc13742bf84720afa0fec22903f907ee11481fa836306340d842c784720b1a160c2390581075e0c781d6836706340d94259846a0962139c23704e509d611b8274858b08e416242f786ca0bda1bec36106f90c761b1831c86330d8c18c431786c60c5a18dc36306352ade11c8ac0941f063455b45058bb614124c9c993141d2b6601882428a07140c06d458f8b5a163a29ec5db0a792b5e1218a0d8abe174a4c8c9911419025628085d281230254048802095ab0d64264836e95a70b3c16d89b09597119c1a48496858708e4161499385b6264a4c8c2cf05b626422d7c171040a03fc092450d89820cd456581730b5e04942aa850c958f05fc5634ad18206118415b8306959f11a40fe437186b20dc2566c5a70bb3176c2ec4acb86b205cc19a836e94bf09ec14389689387270c1688a5e9593128c25584928a07140c12142c388760b0a37ec6fd0d9928364cb82d114190b0e06982c2958f0d64264836f0b5608c237ec70d040a1bf203ec03500f907fe11481fe958b03241624ac386ca0d8417d4ac186c60d9415f41d18316074255fc23901920b0a55ec46903fd2aee11c82c28b7316e4273c5a109cd08061148200957308a42348200956f0fc403381b0956b0e9c1e74419831201540d044178832105c1d04977831201540d2496392c62ad413d8976956b09e44b14967874e090a4b1c9670506258a559c02d124d01660c480590349249e1d682448abf16842af45018b421402281c5610a92140a48ec91d059e249a558c283050a23ea50bca1903de285a557c02503292ab61d5847d07fd2aae11a836706ca096229ac5e10a692aa606982c683d308940f444e389c615620a6c22102992a9e0138240954b01841384aa38216041c1384aa186ca03cc010810502d129e653c8578810f119423183a08107020c0068086953f018413a45ab8aa205562d685aa829b05fc119414b829605540a645bd871216f41ff4a9d85b602dc06d41978752065a54dc3c30086094254cc195152f013c2f1c51909c7178c2714a95822e0d4a549c0ad01012a462df851a851311ec14483fe951f13542ab4a8d88522a2e24884048b7b16f42f085b0832706140c94199830a00ac0cc4a8985b6090a543c24107fe2a162ad85bf8bae16fa26ec55f09ba147c0ca4a83877600fc12744db89b617442224a8187a609b22b6c56d0bc2155a53fc3b100620b6c1224a7d85a602e406d44ff8b8213fa275c56d0bc213aa2eec5070b5a177203ec05f00f929ee11b83f100ce09ca295c0c5018605a224ec36708360a8224dc49b0942127226fc4df0a5515a62d0856894f317b42e145638bc215b226ac4d50ac515de2e385768a5b1784296458589b616122dbc3bb049d135e26b85b68a73136c29c456589ae1592297c56d0bc216f2292c5250bc614ba291c5e10a4529de29b85318bae14c227ac5a90813171c27a40f381e603d4010440588120e342024a7588ce042c18c4231844208c20aec15702ba0522253c4a9094e04ac099816882b305640af814892af255c4ad82851459255e143828312ad06560c2819494cb29d44b8828514c929d6143828312dd) (q (ReplayFast.packedGroup 6 0x7441d88035105a12bc11484a903de0bf4058853701c204f424b874e8a6f08a423f883b027a1b3c105874a85fb07bc21781d30a7614dc29a85870a62173417e41d1806a0b3c16a8833107603240e842fd888a11f423f88431076016441787d305fa0c2c15e88328d6b03540f045ed8986177e22c85df0aa608ca2e9c4c30465137e10586fe843b000c41584df0452077c3fb8849016e00c421786b50ba6140406d81170bda087235ac3b1006208a42228473043a045c28145ed909210bc1d8803108e613fe56b844489bf077c43587f6885705ec2f640b989be1582001c0b9000621220eec00f00322a4a0d9cb09104d000e05c8b1710121f3c0018b0d0fee08a40eb800f0162006441982cf006206cc2ae8242836700c427f80db022e0212001cb1710660b3c21683990366209c00188430d6a10ac22285cd0b060af417e8a9f105e0f7c0ee44fb89a613ea35ac00310862c5c59387f7073220cc167842d0d6a1114215c47308551ad62e680350366209c257816103ba0f7c41780610fa60c642e7c13d010907760178187117a0e22001c3990366209c58b8833059e10b41ea81dd0006219446241dd873206cc41383d5162e20cc167842d0d6a1fdc0ee882d08fa111446285cf0b0e16fc15e887d15591ad61cc8b1710660b3c21688b30ba6111423986b4916710b445946b5845211f423d882d0d6a20ea462c02f030e144c45ec3bd108122ce16885870abe0af453f887d85fa09ec54f882e9033148c0cd48098762212405cc3b50172076c40c8b17117a0b4407347e5802a02022eac5330ba910ae1c78ae4836708a411581b281cf00cc0f540b983b62c5c05c880901ce0b3c40f40e78066039c0cb40b98066065c28f855f151200cc0cb851f0abe2c5c05c87e505a2090a05cc0b9161221f205cc033032e231428f8501005e0ef411480b905a2036c08b842b03ae003c00c80ad00fd10ae215802f030e145c2c18389057a0f541ef82fd11d61f4c4594b33877a0f32598c0ad16090a261ea8288965f0bfc1364a9195220ff2596c09b1609216e02785b907991f861ea83d310ee216c45647d58faa216c3f04b2b87760f32594c033004e1e8a462cb1711892c9e05b80b910562c5c4194b25827a01fa591c0270486138c0274b218ad2144a58fc3a7076a210258ec53d0a1d2c6609f821c8b1b15f42c64b11879a107c2014b0f87160e542014b0d8452031c0eb45dd8bba03ea580c41f07992bf623f844495cb0e64203486b85b62122433c03f00a121962af824290c70b3c0f543f587ea0e220d9c05f036513ce02a80748843009c28f855f154e0a1c13d83bb007e145c28f851909aa139c26b85b700a2013c1e68175011a1084279485f8a2e065a42dc2290456215e1f88067036521562b08521032d214e2c785b290a300940cb484f95ca0f323fdc3d507111f4e1f28a9e805f00bc43187fb05060a1443387d3104708ac21480ad03951fee411878f80660ed40ca851f0abe090229cc033076a137412245338a420652174c539024900be4328823075200bc42d8033032a147c2af8b01104600cc1d4824283d7039c0ca402f90be208c1d4802f0ff600cc0ca851f0abe145c26a80c9048207ac42b830b158a0b041cc82dd05d209bc42a828d093f0eec12541eb805e1fec13e87d3006a074609e80e083770c2c54f402f893e2c64411802f0a66145c28f851d0a6a14042da80db01b22c7443581bb02e22c3c2228443041612f442982310a9a076429e885103d6074239fc4910d6b050410e453395fa208a0ddc86b03760b6c382449f85b621aa104c117162107c610486f28377208c43283a90f1e08a410f822b0ff6077c0ed885310d621440c9851d0a861c3422a84570d6a07c40f7884f161a14cc37081ad0fa6219c1e881bb093d1ad6114873f0d6a08340f580e902da14fc28380fa963b0ed44114b1b84361b02587c42f161e214258cc0b9016e216c4288b1784522c56069843b03ad2c4e1f28400962311cc10e4b0f845210ac21681d701a6216a580c2cf10d50fee2df83fa8a6708a43798ae31601127e4118ac10a3616fc1d783fb08fa21aa0ddc40d037614cc24f4b0d84521bcc5808b09845208ac5844ae3845208ac5714b0b89da146a584c05f03552c1e1dd803f04a12c1611581ca9607065422185b50a392c060f7884e95ff10bc2214435887210d257ec02f03211046047841095f701442f1c5e3032908fe01e802700a2138c11f4af982f203ec28285a706e117060898471063112ee25d85c095ef06041be4af581d6112c17245158a421452526c1cd03c1291e205842283d703a422681ea8ddb03a407586ec92e3258c13e82871499033606880cd02d11d1e523827d12e1152e07480eb0e8d15062a0854a957b017c1f381ae9573086455c45c382122af22d8c5b10b85113e078844f02a614fc0f44af3807a0672578c57d0b51170656d85c10905160611c8237062d1446288858095df14142874aed89ae1562575c50515bf15341194aa1838a06ba2c9c10b068e0522279c4f30529049e11881270a73142c2a84107811a028a073cadf048501ee03d8aa08013039c07281d10a720022082c105020e00822bdc5930af5170e2e184229573042455c4ae982fa0dc22f6c4bd040e17b2573c2610823104414a4435886a12ca572c4d70a3111be23782008933) (ReplayFast.packedGroup 6 0x1fa022c04502d109fe046829284ef0ef40cd404d8bc60132136c17701f509ae304860b074109960b8817b02ee19ba128c28304f62872124c08d08160a5a11ec065061e09d20f5c05f0361074625284ad092502ee4278194800f0ef400380bb05b621b205dc007006202ec1bf81ea800f0ef41bf8007017622f4019885d10c621b20adc52309c1051602f81ae8073009401e8afa800f208400387cd02b6207446787f9075200cc01c838f03d60b3c55b880c80731fe40198821028a0d8c3e9880707520d9401c8241048609e41678817101a20ec11c8aa903c100e61b187d3100e0ea40c280390aae15641c484d707be1ffc1d480391011056e00387cd02b61fe40c2823d1042051446780390752144c2af803303a108f61e983d5100e09dc3ff415b89b6201a0a2c36506c610b4217880d1166200204fc15b047901de0c483a30ff501ce2148404800f001c43e809f00ee001c13b88cf105201cc41f8145109901ce13b8829050e00b41d1824107aa0154143802d00e5056e5768ab4828b0b541448a850b59027e4238077800e233c04f8077103a056c0a288bd1185056e1de8868828b0d8c1b381850752056c0a283d104dd056e015885e828b0e2421688ec824300f42e8407780ee00ac46783a9050e06541ea836106ce147c28d84ef0b7e13cc12483fc80ef001c04f827710f6233c1d4818506c60d9c148827104de21cc00a83d1072a2aac43883bb00ee145c1c4842d10fd03be0e181ca80ef00ac03b409f90fa001a039c36106c601ca03bc3a3032901ce543856108e613c403b811706a1001e0038073117a027a05fc3e7036101ce45e802b119e0ea426e824300e6228416788b481770ef4412409f909a20d441882cf04fa1c4a039c27d048101060bf84c9046616ac56a4007800e201c01688cf074e09f4120855b0b7e1584278805700d20d841b18367069e0d34163811708e6207403983d304920fe201dcae1052d001e4678007100e208440b806902b6058c0a2803b1042205c16a827f06c61db201dc03905aa0e9401688df0aba16d42ab84d50f120d941ab836305fe0c0c4068239155220040c5842f15fe115422b838907ae09942d9858f00760b8c1728041049d00ee1b0836506ce1dec19386d880730ef43fe40078072233c45e83a7005a0a14003803b114222d4164842d048a155c04f8389030a20c204fc3bd10b100ee14288cf074e22f41ab8057017e1e4c46380bb05aa168401d85570ac21564291856309e2135c136809f10ba0ef401e86cf033608fc1e783cd089a10340748457057102fe142802d0592204c2b68244817722f43d84007807209ac46788bd0706001c45088c707ae0f6c3d88285005a0e9c16a82450ab2135c2b084e90aae135445e879306ae096c449803f04a20f3c028845508ae214c57a403b874e00ec1824007870e00e41358285005a233c1d38357059209142ab856109aa160c27880ef0f2222d43d78301057a001c00280bb017e0a3c207809f02420c1604e8b228243144414a409f850a00b4090809f00e50a3e541828e86031e44142802d074e0b24122855909ae155c291838306ae117c1808859007a1b3c0cd823f079e2c8c1e6844d081a03a422b809d013e13e2147c25b111d03be01c8285005a233c1d382c9048a03bc42685610a422262077c03905920a1401688cf01de0e9c42a824481df00e41648285005a233c1d382450aae160c2ac84d707060f3c467845708aa0e1c3c587a707ae0d5c1ed85b30b1e055417f827f00ae0d841b1836705760af400280ef017e0b9c1828371051e1df2182c121013e0fc403942b9860a0c0c27c426b8072233c1d3802d0572237c2ac84d710c20ef43db803d0f6e233c1d3826a85730b5446c426b86c20d9c59183cd0493026c20f82b4807300b447088bd117610b446783a51152015c12482cf04fa0d941b183670ed61db43b382450572099401c85568493061441f40398ac609ac2698389007209241dc45d78bae108a44cc3a903310ee61dc8aab1131136e1b1836715490fc6462804e85c310b404a8a7c85bf136c2ae42c786c2056c0b18363069e20ec0a1429186ca0d8c1b3827104de00641cc82c6827f04fc1a7427786c60d9c03383f104ed0a3e17082df05220a3c27c48df850a091204ac0950889233e1b0836505f6233a462c4ed09c91096263840b02f608cc212854e917b0d941b180c9058122ce11c8aa890fb0d8c1b3886b87ca09ba41dc36106c612441a64833899a0d2c57b482f88e2044c100436f86b20ccc21f836f159a1162415caed0799207e021819a9027015c13f8b2e90130f9c58847cf88ce0c523e4c3e504e51d3e1f882748e97015c14080748e7f130c27c46ff877a00f40cd458980ae0f4c2c446cf877a2bca35ac3bb079d1626140826a8a6714cc2c444ab850e0902251c4ab0946125217ec0c103a60bf40ca45cd86162b122c3c2290e7d0bf629a851684130bf405885870f92082416d87f484131fd400187d9016e0ed4019842f041206522c3c0e70b0e173440981410a75173616a881e8b0f0b5c16d853b0282237a093c171024d14ee0568082841308a428f851d0a0216d406d82090889039e1da80e68a6f0ed40c944a984f60f4c1ff42fd8006078210ec00703a5074613d82408367147c2af82448163000c3e7821d10561ad43fb81b31092))) (q (ReplayFast.packedGroup 6 0xf4c13d80571582259c28b851f08ea11dc2b1838909de16241e183c1077e01d4046803a8cef20dc01985cf059e22dc58b8883085e0eb4017818707aa065428b8389077a23322e7c6a50cee0a1c13d82830fd2228c464803500c2173a352c209050e19de29c8836886b0b3c16a88b70616232217ac43503ad096617a82588c0b27dc16c89fc88d7096c15041d588d60752301c3a71645073e21781ef039d17563028603004116de15b8af48b5705dc5754511880211e227cc51102d113761d3878a805700ac0ca8b0b00e110061cd83910801134e0c681c288f30dcc3b3420d842601c4106847902f613e21c1c3af15222b021c0c17702f619da0c4c18900aa134a1bfca8f0b6d068e1d985d50d49066e1c1838106fe066c0d14383832a137428b83830a5a068a26ec4dd0329131626285ab0bc918260858181068e051a238c5d90c11044e089847103fd0c76089831c8fff0ecc165847f0d4916161d885848db3003436c400186be0d6c00045e185aa232a2b7c02d0bc215b4120456b806a15aa2b3c061006a0202134c061010100062b384d50ade155c1348001048117861af835b0bc11ff616a834386b60d641a14585859e090c2c282bb86b60d7421682ba868711ec1a1426786be0d6c1e98266893f0d7c1ae849e8bc3015c134424d807e09322b5c13b0bc112a62b5852110a102ce05a80b3016e12a23a7c0670e9d1fee10d849a8023004400d80808ff30ecc5814433886e10cc259474b859e27c2264c0dd01be02420a6c4c90299116e225845a89d71d2c275858888b303ac22584c304661534282858b0bb209b457a82d308b10b9e07582e68bb7176c2f244c5898a2ba204ac3b10aaa10bc04a47cd878e12ca3d8c2c905aa29823d7ca0f038508c60bd82308f4f042410a81468ef7102c3bd47938816164237ac3ed04dd05360bf814c8b23131c2c8822e8de70b6c073467b876a1db2335c13d0de5055623481548b8705d433d438b897e0e2a2b4c4670ad1086610c85c2801303a4004466792de09f452146638cce19ac15b866287d30fa4137459d8e021bd4361455b8b3a156a188c32f06721dfa08ac0650622045238eca6105a2271a2ebc5d70e3a263a2ebc2cf05b6261a289c4c50bae144a2e5c5cb0bc9049606b8124883b0f1414f841c8ef7172c2f746b78e0a010439445cb8b961ada37bc77b0e151b1e38286c7040a1bda3c8c2d50592247a3c5c3b114091e2601e803f13991db61d683a714051d863b08901059e241a3b0c2db05a2247a38ec2d113e91bf621784448de700d438e46a5885a11122d2c3a90241013601e804c8a1b29ac1678a588a1700fc01e8a0a864f10ec3b0430f875e06520b9c5a502e50806193876c82ab085c100414f83920abc0a78203042e086c0aa8709042e080c28541558b4a1a942a88155061e143426483708a1b1c5c364833d0e51142e3538b1b0e0a1c3437980ff0a190c3e35285510b4a1bf456386c90d5e1ca406b850a829f0c3c0a746d182ee17920b9c1730da11bd610286f48dfb1bf456387368efb0334160477b8ef61b2a352c5a50d4a130c11843db876a0f6a2f2c4c704650c3e0e481c507c2100c153830e829b17940a6477b840a1bea2efc4c3089a177a285c4c3024a142a352c5a50d491ade26384228d4b08cc263873a8a1705542858adb0d6e16bc35245a582e605dc0b886a48ae70a2c2b985a48ed70fa414d826e897710fc19984ba8ecf258c14289708087010c0ce467b82ee05b433d476181a60b123a9c345092516f61e985bc80bb05b4112805c8e3b0324070438b8982130c3b0417382fe05cc0bc86a2861f0e2c18746d18d7605b4368430f871a1072080c10101fe1d4a02ec0ff061d016e02e805b02d10fae1f581ae810b00d404286d980320382337c10102a518fe2c785508c6f05b4568450d81ae1432292c57f0aa104960b682310a9a1544282850b0249143e074844d0a4912a6254850e824b049407d460b804a2a5c42841d583aa07fa304c4b7087e11621dcc3b91441179e009801d0109178e01a80e08bbb18f431f83a08b7318d431b83a08b2726f414389328907081c22e843f0905160e19883330e3915ee15e857b011d15a61a48a988a4b177422c440f89820dc2078c0f105c90c6e20784da83d303a40f4410f86360c540878aba85cf112c1734513898a0daa288c52b01ed13d639783370e2513ce57780fa89e309ec493410d8226043416244e3804a214401f8a9681fb141c07e44dd9032145a1fdc3fb0a35028627a80a089b70f0c40f414f895a129424a4125829e0492254c53d03d1117e16d853887bf0f7c4f6827913fd0f6e01e83da86071134181444f898205e41b842ff81720bfa210c27b154d066e292819a881f14a42b48a9a87fb0a0414a43f982ee179a1f8c5b9009d0f7e13d828313d50f6e013804f09c62a9a1ebc27b12a10ee613e895a86df017c04043658dea081c380436394aa09f44bf415b804e00f437f815b009d0d5e0da86fe86a320ac120404d804a0132170c2d305c10bf621882fc861f0d742274305875a2a1a181c4b706dd0c061d6842085ff0e9c56c42e3805a237a163c3ad0951023e0478ae6857b040c56e4293876a0a4a15cc1810b250a5e1b18a74852700cc1204291874e2a9a147c05507aa068a144c30b04e907a622681e88157006400780ab026e) (q (ReplayFast.packedGroup 6 0x18b20d7c2370b19057e15681d281c30c7c11d843501c105560aa8017047208dc220415583a609841558155069a0e4400e839b002608dc20380810ecd05560e9841302be109400e839b02aa005c3104155835e0552130c62d0447098431941d38c76005c11b82390a5e0efc260856b08f2074c220834e83a7074c00b8223084a094600e839b090a1882111c4c1046e0efc2b5847903a6005c00e839b056a18845508ab883a714bc31785c5046e08e420081d3087e0fdc11a8a6305a22724056858683a714bc3178017046e08e4329831d069a088c1a940e181c20cec0e9861684970b3c512423b86620ca4334407f856601fa00bc0170c5d038e11b847514a9005e2e280e30c520cec00b862504a21624125423594be0d8a00bc62901c60cec2e2843f002e140411a823b083108d62e2801701c618a42808347046a098c3124235867610fc2258447089211342ee85f306e608d2131c33b049712dc24184710bd108ee2b1813d097508d611a8237149e28dc130826304762c84125426b82ea143a128c45d02fe0c32111c511027a0dcc25d41d3863e0f841e040e3802e190a070c0e106820cf433240e18cba0cfc32b401f84a2288413c8a2c802f007c00b8435063e11541cf839107360e5c3128205158e16e200fc01704720a5c307401783a618cc07082af002e040c230835b0446171411a82390cae17ec196816f05d20ab432d83230a92054c2e380e30cb20be417b401781c218cc23081d30446171432b8611069620cc1e9835b003e005c00e80130cb60c8c17c858f0baa16dc32c40e18c66074c070826b055e0a8c00e8013022e01fc19782390cbe17f403683c306e60c1c15b896c84d709ac31980e1065e045c0e9823704c20af42cb857705ca0a2c1f9843085cb0e441cd823700d20f0c201847884d70ab40e940e18c66038418f832905c903860e9826b01c21892297c391003a0e6c009823708061662135c61506960b92070c633020611840e980e1069620cc29785530b8a0e7c1c8839b072e09aa297c1d3106618cc2cd82bd0b8e0c1e15182f90cc109ae15182ad05f20c1c15b86630da209aa183c23704720c1c51e859504c2162c3308af50c0d038631981d3003e004c070852f06e60f0a297c52f04c20a8c309452f846e08e451e82d1135104962618124864712fc29785b3089a19220e9c63303a618940208321064503c615b80f08bbb113432545cf92da0b3c4bc45c5873e0e441cd83970bb9166654987668b1311343264511846e14442c4458d88f215aa280c391073608dc20384318bce11e41e1405988620162174c08d011614020e9c39f07220e6c1cb85b882c70ba411840c182c612ca02cc0c103de074c53b8058814305f4050836c8ac708dc2b14589880215ae2b587468b0316043334587803a004c592456b84f615aa2c0c279050a25822b5c28712c110861d684208ac725cc2aac27d149114be206840b0a0319142128654878708d412e40438786010a260c3910736100a25dc239093b2b4c4df82d114b512160d78ab888ef05f405144758852100222ac3450869110618e862086d713041b54435846e08e43e74347868e0f82212c41b046a08dc04c82a0883308e42074413846a08dc20982a0881f295c1678a6687c7295c16889b887a70acc00e801301020f4a1f0c10b0b010f4e2678af7046e18a4214847887830cec194866c85cb0efc1e0842905c90f0611b87670cad0b961c8839b046e0b9432b43bf815a0074009808086470c8c32b435181321272186c20709750bf6245848509650b96201876685c7238c14387ee852b0c8c19c83310db508f61f083e3096508863028988843b26f416d8a6a841b25ac167897283c700c412041cf885e074a0d9c3a7077a0d4208fc1ef043a069208ec17d081d03f622580eb0816023414a858d05c90366185832680d70334185877d00d60bb41cc823d02d102f621982c4816f018c14e827080eb0c3437a406b86160b1202bc08d02e208841af85e5084a1544337854f0b8a15442bf84f7098e05ec523840b011a0e8c14a80a307a601ac1ff852f150100ee0748b1d03d1002641b8057110600cc1da803b11a21e54017821f11aa10bc03a8009110a166428b851d0a5a14d42da8543016e11cc22080d9085e07bc0e789770832074c109820f03c607941ec83dd036e02f408f873e816f00cc2cc851f0abe02dc46685a10f6502de01d88d1016e03665718874816f0ed401985990a3e157c0d988c90a3a150c27785170a6a14b402b8883085e1e54017821f00aa07bc0e78977083201640e981e303ca0f641ee81b7114602f410684351529002646a8033076a00ec4688229032a147c2af81b31192124400482db1632203a004c03b11a20ed446a8057110600cc5718875032a147c2af851d0b6a140428b8055085e00bc0c38795043e1fe422284b7119a0ef42d0845503be0e2440783d907ba02dc2aa80d90b66047400480fc83670b541714075906e00cc1da803b11a21fa41048075110a161c2b588c9114614dc16a8279036501d601d88d104562af443a8057110610bc01983b50b3207bc28b851d05fa14b42da88b700b2228c1f287d3037610d457e88c880af2c5c45b88d5059e039a01dc8d5075a00bc0c387950452087c11585cf059e22dc58b8883085e20dc019867710ea215c58488a30fd2) (ReplayFast.packedGroup 6 0xa52086c82f064e07f40fd843702190c5e14a8329067a1b7a085c10b062d0f5e1cf82b4822b1dbc3b8875502fe1a5a068c0d102290b2616a82c913e90f4e497827d13350f2613e89ee85d30ba458a43c784fa0a1c528405b8106037c098805a84ff1c7416d82cf136907de1f781f704fe0ac21e2c70f029a1ce21e1c90305b6248a188c311126509d6340814d0d15018e031827484832a14120408f8e061b84047870687831b040368680877f0aac15f43a188360d4404c87ae8183030408c439f8836031604c81c280f705a403d84528187178c36c80c501860294559439d815a0dba1cdca4714f209221cbc1bf07d50e4e4a1812313190e4649c812313010e062f2823307161e121bac14d0e1502ee1d483bd0175021e0e880868207040c36e4347876629ca189c135025a0462067c0310a05032e06580ce860b12045004017802e0c4a17fc2ff050e0c12060c0c1068d0dae18582c086cf044c3a7414b8692052a1b1c9bb05b629a2190c02d06410cd619a86a686c30b2452d420b829e082a16fc17708b1089601882de81b700a406d409585b602520ebc43903ad058e0b781628077089401d40b3844a02ca1aac717029a1c02067c0cf02310a0649f828113d10d4e1a988f504f623ea1a9c28704fa24621a3c0cd01790196032827086830cac39443378e1e0cdc380401381ea004a19fc20509bd0ce60a68736866b053435743338f1e2422197c7170bd61c02196c3fb03290cae2c184f485670cac3984105820a0aca0fcc2c30939075e0fc80cf03ad0c964ae8953047224ea191c0190f910a5610087730ede0cb436b4201852a0802190c03112550bc60b0825788a2095a03cc28707ad01260248104802701e40094015802a0bc218ec2ab15750c6e24484670dea1d9a18cc2db14e1005e16b80168627005c16d89c286230b6c4b9425784ae0f22186c1790ce50c261558307819a2aea182c27d13590bfe49b827b126104e609c837503050bc600c80f68417121c2468168810f0f2404341ab84160bc412e414580be05140d542fd80ca1f22097c137025e046217bc75d0d5a03fc3a141a385a6068a17ac2a10569031e01e83bd10b5016e02d80808153031c01040a58152029408c40c186260302174c82f064d024604881c285cb0e942e842df874a2a22139c3b115b1005e00b82c905aa26da0c9c27304e20fb418c4045875e064a003c007008901ee003807a847b001c11e40bd800e02f215bc00705f90ace00384f88563001c17a406b800e01aa02dc00700b50aae0038432819b001c06642a9800e14aa0b4c00709650466003816881b702d408c80da8057048c0154239885a08e2003cac30f6e20e415488cf076a0d841b3800710a2146426b8b0105690aa604d87b710720ed4090886080870bfc0214297850e1e3a13fc0190361098e1d986fc84c31cbc192872684b30ccc19087328403096419a820084b31b5419086d284a30e641c784028477002c3f24239876a00cc16784fe84630ec416a828308f60b7c493420787ee172a023c011008e107c1034047808e18d403782030bd6188a023c2ad0c7101160238044812f025c010407b878a1f32009c01300f504160098104845f004c26442278026105a043c013010d03ce00980f28043004c010416180260e82060c161018107fe25e81fe844709f42b7417f82fe1312084c1790211082e1e38258831b0ed426e412782fe0e02048c013036a0044048410986620db2081c33d062101be313839d0726049c20f8403031e06340848acf0c3e01bc081801109360c7c1a486310af60a9c31541278c720724081c1270bea188c105835b020605ec008808b044e17fc31e84c3046615440a980e90c35082e084820b099601bc5658630824f063c0c68109159e19440c7818d02122b3c300818f031a042456781270986193a093c18f031a04245678647031e06340848acf0bf205d432781e7046503fe227815f0b4d01be30682310bea08c4117818f031a04245678623044605c40c7818d02122b3c30f80ff0c4e00441c9839d0392100c31c8237098e17bc318855108c20cbc2a48309024e0af403784eb0be108c611882ad045d08de26684988463004404d8206845f18d40c7818d02122b3c311860d044606bc313420b8022081e0da81ca83cf057c2a641098c82042431184bd045e153430d85ff0c7a05dc0af41098c46063c0c681e7041607ec084860c83cf081c31140118c32071430c81e7002208b60e382b4840f081c30f42238c1a081430f421982f61792008c6190c4e071c008401b82f61dea008c1c503ce0e741c984030022006c139858c83ff081c11841e78132106c26941d388ce125a0d7c339158d057e07485050a7a03ec0f480d5149905160ff81fb07de05120aac027060903c6132822c81c705dc2ed826c81c30ec4121407f8662010200ec4ad092d005e4d982cf1385004e314862f02be03840af80130c5e005c2e28237047201fc00e834d06aa0c74329843f01c6290452f82d1027a26ba03fc15f0026074c31780170b8a0e7c1c8839b072e08dc11c801d0b7218841b5831d0b4e168c1a786330b1614f42bc825104320a9415881b5039a187431685f7089a03c413f831b03cd007611b8239147a0b3c527401383a600740098155044611541a3807f07220e6c20381ae8447055411181d30552)))) (q (q (ReplayFast.packedGroup 6 0x11dc0874103875e0cb206fc55b0489029e15780a6802701bc009815c814f0d2c00d87fa811b102c046400980121c4a049c6a1014e024a068c177089617b2053c0a7055a1b2a053c6c105461b14361840b011a029a057c40b040d029e1578678811b02340ba86d10b96154427b857f07fa028a049c1830d91023e019832080f710a4582405d897e16c200bc2af002e077c02e4017820601ec0e48405090e12345878251015e029c0e28a8b04060abc10d82170416114c153809302320bf400b81790f9e023a00bc25d05d6005c06f408f82e607240a383550716023a03dc2af00ba034412d82af015a071403d83550406086c19a8593029e063e06b80de829f1b242f586c080f7080c0e48049065e014420683c507ee01ec0c740d181a2040e157805d839201740f3833501fe040c0bb87088207079c07f815f0e1215341c040d1815a02bc0e280a704060abc0df81c901360d5412e8049081a034418f8191031e0fdc1e2814f05f6037c0608360811f040c2f5837115e2023a0c7c5130b221c22068c203037e103412e835501361d9c0c7821b042e0bec06f836105da034408c418f878a0fdc0c7807b8b2201ec38441038dc61c8439881030af61be20f3c3390e19075e00b83730939074e1768306839f07c4387408789262b2404341bf83921ac439a83f90e1506be1f883ce835711a4266849481f703ec1a04191891e13420c7c92513fe28d42718a6c831b0eac1ff8a8514fd060e0a686c082f30bcc11e407980f20ee20b5c16b12f60a0c4ba416b850e0a14536415987520e941d18a068297170450781b108da0c520a3c70d0d9a1c6c0d78736826706541878346822b12bc24a4105824e0412087c127021e05d434a410f824e041435d40418dce0104377407b8bd60cda02bc56509f900de4e282871269008e4ca82871259006e0398429000a086c0ef8491042e121c1f9808300460a8c00d807b00ae00da03dc03704420c4414283c88037094415183f305f20b2400b801a804710a40028073042e121c24681cb045601ec12d8023056904160be830c81f70cac19d873881eb106c15a40f18922001203dc25100f5037e38285eb0e51037613286a280b301644aa40cb8f62080202cc94d129625ac02c8960818b0ecc55740a9831e02a205fc4870635024e07a81aa80af1e3c110405186ea1cd2024c6e1029a1b8a00ec39f039500260368686800b0124202800903a60a8c435801d04a200145628051080a020c23980930dd21c0436187190d061aa438880e900ad024e099823905cd01461f98036800b020c20284cd031a074c151886b01aa11cc12883f305f20dcc36c8ac5092e11a405f81db006e092c01981950a2e147429a85b50126001402885c30dda03ec282854d01961c041e080c4819703c436886f68127020c04987010d861c6434186a90a96015c3884093818a024c0fe40c5849606442e7409384fa0a1450c8a4f142e073a024c405003a0024266834b1066125c25782f901be060402381cb045e012411d81048013002406282b5003a097414c8253053e09445878453010610140e5822b056e2afc0fd4009818a0074128825d008e037415a80df01260a641298255157603dc004805b025607ea062c25b056a00740e58351083603140ed836700450176373814d0ddd008e1d081ca803b0074011840503c2074c193849d10660fcc15180378e561c7c382840b0645006e00d868680470ad40f0801d161e10142398251039608ac1cf841b031a09741f3829904a607e42298037056e12d4250810f057e0fac08a853b03d60dbc08b81ed0f4e008c0b581790662052a01bc1f702d1007601b81cb045607840e682f9080a074c12882bf099a0fcc151837b06e6007424b801708d2075c06581470112017400dc71f0e0a1cac363801a806f0c94571840507e600da0a5c211029a08cc35e81e70e9100de0e581bd037e0784023833d04be283c033874f03ea052c0418183006e046407982fa829707840e6814b15960d2403484b5028e05ac17b83ed02b20ac435d87570e8a03a40f4815f0a7e15d4283828b05ae03ea158c3710562169c35c815f0e8105660ac82b10ec50fb60a682330a9a1cdc357815f0ddd0bde1f582f7029a1ca21f5c75f029a1e02198c8650a890c961eb81ca80f7097415a829f04a601ea0e9c4cd068a074a0e0c1c103950ac6198857306e10646158832482b306443ba869902fe1d62024c18106e6096c0ac815d00920522173c2e701ce155410641918f0a05343b2403b811600ea028c24b0066064428f84e700a2068e3c8891c80bb1a4433e869d0cea01743474179933e288c51481a313b5030617682eb0181027e1d3809e81ff05e407f410581be04121f0c4bf08450f264dc86f314cd06860f781a0862f009c01888fc83f707ec08a4239841a09f411c8a3a82070c5c081433d88d60ad204bc0b90d9d024e0498096847b08f420e8168803b129400e42b184f2257c3ff89688197032c158432384ca172a164c2bf15760c8c0874133867a0b24167827d128904ae099812b02310d864c8827f0ec216942eb433d859209f449e432980aa026c01542e787922512164c9e7059e27ba08ac5810229092e164824a83fb0a140fe42958c7e0b9a0fdc1fb081d092e3a58a00840329bc1678a5c83fb092c51741fb85aa0d82081c2010206) (q (ReplayFast.packedGroup 6 0x229401882db01b1028608a80a10f961fac08a815b0fe600c409b82db01b21f8c1b980f90b0a1f9a07cc35b06b20c2c3bf40d981f215b427840a1822a056c3f987d101421f9c3f5837301b21f8c07c85710a42046a06cc30b027e0362050c033022a056c3f98137059e028415d40d9822a1f7c1ad8359061605c406c85cd0ed61f5c08687db017a07bc1bb87508237045409b80c50f3904560ad802d02d205b408a88d3112a051c08d411582d2059c09b83b1044600b40ad8173116222740a982db05aa206c46e81df01920c2c1b9836b016e0d341a782ed022905ce1d88223005a0a1c08d85570aba13542cf849f111a05cc3fe889682e70d6c1ac830b06e61dca0b6c169005a056c44d88e50f7e046c547810282d3059c09b83b10446096c0b4815b026e0d7c1ad85e111a62294185828705321da20b4c1370762088c016815b06be0d6c070855d11a622942cf828706860a64465830b0ed1059e09b802d0b0a056c460811b0aae13540ae889104b622e20aec49f117d056e1af835900360abc1538720813f0ec404f415381c2051e547849e826f1f1c0a38137113d051e474884b0952127a09bc25b11ad04ce016811b875a12aa081c35f06ba093207cc27b04cd03d628f855f052503b610c8525049103960cb8132815704dc1f1819d059626c2001c0030155004e00180128183000c06040dd80060efa06dc0030639031e0018312814b000c05240078006001a035c00300d502f600182aa8163000c154409b800605a203dc0030611015616b805480ef20bc11b82b900e3024c19f81ce80bb0a1c23e80f8809f23fc4c189a3009e2694428899f0602096c4cc405585aa0672027c8ff1346013c4978429015a101404180a713060ad414688510a2e1354541899904b6267a027c983009e2684142878e809f01a40ce80030f1e039c1e982cf017a267200bc003002d00260048092809b105407a402f8b5609b2015c0db0b860372001c04d005e00ac00187a30f3e013c3e0828708be1f12027c7c508be0a1454687b8809b077c001402f80560824081879a8057000c01581df041100ae58f802f007a009c001802b0136013c274856103be17443fb812b109100ae58f800300562c1401783bd004e107c0d983cd050e16ec29088510852210a015c8410056026c026402b805601360348b0500f6107c17188e303060e0a015c02f03920f6c03482e3050a2a2c46d400380062b8c03b802f007a009c58f84b102ce087c058805d0f2e221c43b884100aa0664214819b0a2e147c0db818909de03bc04d802b009a01c40b680e502b9017600183f315c602c403b802f007a009c58f84b102ce087c0b9878d105a209c02a842901de026c027815b00ba031c27084e5036e06e4291818909da0f8436780ed00e217240a3811b02a505ce017803d0c16026c00d40b1800601dc017803d0162082408187ef0fea0b942148b2c80ef000c57187bd07e600bc114821f16521eb43d187870f52065c28b851d0a5a150c03b810303b61e6c3d5805503de068437281a5037210a40f283dd0df605cc2d840778f461eb40018ae30f522c7c104879f065201ea02ec03d004e0e9c1de81ae800700bc0c683bd00ba000c05882090066065c08185170a361fd43ee87d90fe216fc23e842f058e01dc3ea405d80ba222414b882c80bb06ec421818d074e00bc1de8187005a065c28b85230a32135c02e8389079e039c21e88ea80bb1e64017818d077a0e9c114821f04560f440d6887907b20f743e086cf156a0f34226805c837708a411581bb07a20f540d68297104d06ee143802d031a0e9c120818d074e0a1c114836507fd063644388e303060eb44208033032a146c2df818d155a239a0c6c8e305c60a1c081820882e30c2c3a7409f8486156426b855d0b6a110c1c28ab480770a442b084e90aae148c1de803d0dfe1b3c04f823f0076013a09bc3e305b20b3452d412f82e2174a08fc2db05ae299a07cc0f9070e063205ac3a50169044e1d3842f016b11fc16a80b481f30eac2228a0d0b59034e3a78113141d030e2968535085e047a05ac445141a1682050c3af0a65025613d809512ca0fcc1e34095815a020c5228a530506292c1b98141143e045c05680c3135600c41d68069115a22ac45782db08fa0b8404a8a3f1436034c21d82c5025e15a4044869f0d7e1e0c0ba836d0142168c07c80cf016a1362061c8ad018504be09b81d3025d05be1d38b2a80b7040c02d410f899a05ba082c10f06d204120b7c4670ea5036e0b6816f02e219ca066c0b509f6036a055c1bb06160e6405b82c5015603320f4c4db01722a9a0cec9c7120e263c4cb8039877a00f401281970a2e148c0ce851909ae147c27383a9156a013c5998039097e09aa05ec3e506160a243b58019058a02f41c7848b084e2c4a0e2c3c100da081433f41bf827a126a0c8c4cf15ed056609e853a82072cc4584841f00d2076c41181df037e2ca4058853702b2060c4718191020505660ac802f077a213a0dfc02f030e222c41688871102222443787ad10a20ea41de842f07aa14520c8c8e708fa238a0c1c7e111c505e612c82b30e7105ce25c84c7041d057608d84f2829f0e444e5414782da05c435340c3827a030a095c2db04e5048e091809281fb1ad45958a83160e03f443341198532097208ac49b0256129c08a40a38146) (ReplayFast.packedGroup 6 0xf0c1b18357132500c600f8035094600c200fc01f0036126a00fc01b099a029c02981df054614ec249846503a20edc05f8087003e1c4c12d80aa8013024c004806d01e6011c04d80ad014a0af406b85090b5d018e031801c80cf1c4c354809301ae1c042ce812500f6020c080806680d3120423f8928809301a4024408980d2032a03dc0690eed0076034874f003a0fa4077403580d20a6c3b58345006901de10981ed162901d6034803480e324a416a892480d30a940e382ad00e21c0c37080a90e121c040be86a700d216a4084870480e30ab405e82a5038e053439080c10dc61c5c034854f017a174c39b4069881215f4083827d0821019e263816280c3107c0304007800e178a029c01b021d013621480dc8053006c3fd40218036275a00ac20300ed000601380008027080c038400d8052014a005c53b0436002c00982f90a7600540ee80e5001a03e407b80c6801b004c151800b06f20be429d801b002a032c0ee812d0282001c00680db0326075c06c87128027002c00a84d1002a032c29d8141026a096c01a804d003a0264150807b00cd002e00a80cb0a760504003806904ba091c03a8021002600d400e809904a60e7400580c68027012410182a315ee12d42528215002602243c9809480270e6c3bc874d0eb6117421581ff0a82004a00ac2ad038e01a400a410593fe27043798a70802f005c13a4103802e159a03ec01700f902f600b8126802b005c00a401f803e02f206ec01701b901c600f8070810f007c0434009802e0022015c0170055013600b804c8123005c04840ef802e03ba00ec017003903ee00b810481f3005c0e040f3802e0f02072c0170475033600b81388197005c0e540c5802e1a1a061c0170d19030600b868a815b005c33840a9802e1a02052c0170cfd028e00f81608137005c3424095802e1a6a044c0170d25020e00b8698808f005c3444035802e0ad200fc017008d0016484800511e6006c14b8914800b001400b8083011200d409e8269003e0cca044c909009e1bcc48b4005802e10a40024003800601a400d808881170a8c07d400392b2005c0458567009e006c5188095050628ac0018a2705a2039c4ef4095802e022c2b3804f012a000c51382d10e250256515808b002e159c02782d70e25022e4ef801b146202543c7408992b2277c14b8a30810b1c2438683030e0901f6003807c8103001c042406f9466269c1698a3880c3131c054870c80bf0f54061405d85b6017200dc0170035016e0bb82950ba50146143894880931ac4028870b02ee0124053873d0e561cec21f85ed089a1bc2024c0930de21cec074870b025e153428286370e550086395872f07ee1c4a007cab10181001e01a80ad001e04f4098800706fa064425281cb001a0202003c0ad00d2001c0e38015820a09d40f380490116028c20485a90a9e04742e98708800f02b409d81290262072c1eb803504d2017c01081bd072e001c17a400f801e018401a8081002a016a030c00f055e0bea007c13b00de00d405280f300c20bbc0448351027a003c17c822c811300d409e813b014a003c03780f305da018408582ef05f2006c04d81cb083e031433d824b0346032c01280e50a32135c07c80890799029609480a500b5030647c8287124902261dd83bd1411004e0448151033e070a007c15700250036006800e80a7014c0664091822e0712009c165002501ee060807a80331c6c38a87130e020b7c354400f8032017c048400b801e002c07b40b18dde17ac37340a9898612fc385402180de01f402f8129026202a40108145037a02c204bc0970b4101b6036809280630a8c01840fb954606043048aa5028503c6019831680cf019c0a5874e81bb03c420240bd81ba02f417840f982f20984394402d805a009c01988f080e301c408881d502c206a423740df82f605d435340d981ce0f7a062c35501f61ada059c98905b627f201dc2870a7100460da8011044d0006000803a81430004059409b827606fa03ac11f00aa26e2018c07506ee026a000c031021a000409b82d50bc220f4062851709aa040c12d88968063043406f800102b604dc1d88027014203e408d80d90062159c4588279048a158429080c481b3000408680270142037c07c803502b6237406c8269114d03e6000810d004e04dc08a80f9027e056c09b81470062096c469414784b6232a09fc15b026e225c018889c8237056c09b883d0062211208ac15b026e2054018881a821b000409b810d05aa1eea086c0010f76043401987a4821b056c09b80310f85037e06f80ad022a1e7206fc001022a04dc08680df05aa02b43f640df81be009c09b803104b6225c0818a8f01c100c61d8803081bf009c09b85e101bd043608a815b015a1fca07cc103151e04aa06fc0ad014304dc1d8811502b61fcc3f680318506037c1a140018142056408680a1026e00c42c2800104b6046a000c137006216141b9800101f2000c40540f985b604ac07c81470aad000609b803106e60ec40ad800105b604fa0a3c4d502b900063d0881b100a040c13d8000827f056c09b835902a61dbc04a88e482370dcc0ad81371006224444e82db01f20364446410d814204dc3da8027023620440868585025622e42ab830b09aa2a9408182991129046e3da8027026e161433588b88063009c01887a0821b056c09b88d31022))) (q (ReplayFast.packedGroup 5 0x285200ec0e70a6e146426b851f09ce145c26a8033076a003c00d82d5059e284400e80fd0241007612d8a34802f1e3c29b851f0abe145c26a800f003600440f0800b01ce007402a8105019a0dcc12d82fb00ea0b7414e803500d601ba007c00f002e077c0118005008a145c03e802504f6040c00f400f8046005c00d8025001e0a1c00988f6804b03d40224023802e0204012830f0a2e005c0ef80d50036008c14380310026039c1068955006e25f401c8948806f0a1c008856b129a05c402f894a80630a0c1438025075e00440c2816b129e251c4bc83bd085e0fd405d4023804a03d41874017802e002c00881e1004603c4187851f0abe0ebc01881e3050e1bcc4be4031803600dc3c740238062008c47b83c30075008e018801b0046003c1a980cd06e601d414e806b0ec2039a011c02301e20c3c28f855f075e078a018c02301e20c3c28f855f0a2e148c04481b50dfe0a443798050804703c4187851f0abe145c291801b011206d4011829711dd008e37f80230521007e008891b1222017c48740198026248200bc01103c1005607d80170092006400a86e68033012400a80850e1d004600d867b011206d40ec81db076e03c40ca85170a46006400f843b05860ba458a8011034e095c051401f932209fc37f8760803300c4024825d048e007c1518018803f076400f403183b2002400fc6eb0e5a1ab407f8728803b0bfc09582348033031438280ed0e3d005605e817f0e721cdc3778729087e177a009c373063e035402480610061002617c83730026007c0248203054600240398019003a0fdc00a87050f261c7a00ec04901861c3c0468722802b012419d83f70632077c4e0401385f200741bd837305460024039800900321d9c4ab8a7b002a09bc0328271072a0e340a48012803b14ec08b82f9007e1c4c0248061003e1c143968725018a023400e403f8a76002c17c81dd0102182416081d680630cd401780e9008100be0178af90e11007e3548049003e1abc00486b3015a1a9c06f80af05461aaa00fc6a700fe1ab200ec17b046615342ec858b0a0a03ac54e845b01a2016c57a80e3007e012c1e5824f00ae29f2004c04d099a007c00e81df092a11940188345008e0dcc0ed8053014e1b640ac831f00ce024c0d8800901220162004c0a7003e00740ef8345063e0dcc029806702b20a8c0048954806301340184053809a085c0d5404d809a007a023cac508c6125201acb071536284a00ec0a7003e0d1401a8373008e006c0d58713003614ec363801d00f1011e389800b003615ac00ec0b7003900d600d801f06e60d140eb821d01660c9c0f0800b011e0c3c28b85230112) (q (ReplayFast.packedGroup 4 0x278c4ec837f0449000600c801700160004009800e803b044c4ff400f89360052000c0070016096c016867b003200ac0008a0312862784486898d13a20e4c50389e50a160b6c0678043013e2c8c006c09d01410006003802d0cf600ac00e8089012606d40a78001001a23c449589450dfe0b6c05c80e0801b001c091828711fa07a44c24001800e07840e68005009e278c4e5800f12761e2416d8187001a000200ec0071282262c502805d0005006600b82030092024c19a80b100c203a40c7802e802f0024005c0070016076c0ef876d011206d44fc89fb121627544ed89fd139e062c217847d077a00f413b85270a62020449f8017051e034c4e94017800e0a042de89e88017022400b8007036a242c4fc89cf0dfe14a42af89fb0016001c0da89f9139e1bfc294855f00ea046400c400b800e242c4fd853b0016022c00cc42113d1005e00389cf13f624fc0038089036a242c4fc86ff0a52157c0994011851a01d2007c00713c20a1c49d40078036003c29b851d0b6a001c00b81df000a0064494801112262494038806904c5005e003800f003624143798928800f1e3c007801b002e039c00e850d0192001c00d856b14ca1734185839900c5007600d800f002e08740734017802e02043c780170026006c00780d502d61d9c12f801d0072) (ReplayFast.packedGroup 3 0xd8007001619ec12d80150002045c0018005140624344e88a0713ca142c013800913fe004c1b9898d01f60b6c06780170c06025c006809e8013001c16a80b508fe1684217842d0ac200844f9854700ed0016005801504b600040018005063e0dcc07d804900c2079c020833501fe057c56f8708800b00a400c80090789000e003800313c200144f189cb007a00744ee801306e60044007401d804e0a0c118847b070e055200ac0010436002c00480148033001c23e8304802f001c4f08017131a076c009801d0041005e013822505b6155c2ac8b23013e148c26b84570dfe07cc0b740018a760002007c007009e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14265 : (runProg 6 (evenMask 217) (s14265,get4 s14265 0) p14265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h44 h84 h86 h88 h90 h92 h100 h102 h104 h106 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s14265 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6120,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1497,(R (R Z7289 u82 82) u122 122),Z1497,Z1497⟩,(R Z2800 u102 102),(R Z4074 u76 76)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z6406,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1934,Z3197,(R (R (R Z4788 u22 22) u86 86) u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z6742 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2302,Z3418,(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102)⟩,⟨⟨(R u79 Z788 79),(R (R Z7037 u82 82) u83 83),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u49 Z2510 49),Z3688,(R (R Z5848 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6168 u122 122),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7710,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2860,(R (R Z4268 u22 22) u86 86)⟩,⟨⟨(R Z375 u40 40),Z6608,(R Z375 u40 40),(R Z375 u40 40)⟩,Z2029,(R u127 Z3248 127),(R (R (R Z4905 u22 22) u76 76) u86 86)⟩,⟨⟨Z686,(R (R Z6876 u44 44) u68 68),Z686,Z686⟩,Z2349,Z3496,(R (R Z5393 u22 22) u86 86)⟩,⟨⟨(R Z1044 u22 22),Z7124,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u113 Z2540 113),Z3756,(R Z5959 u68 68)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6222 u82 82) u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R Z7807 u122 122),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,(R Z2987 u26 26),(R (R Z4310 u22 22) u86 86)⟩,⟨⟨(R u1 Z426 1),Z6667,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z2131 u106 106),(R u63 Z3270 63),(R (R (R Z5077 u22 22) u86 86) u96 96)⟩,⟨⟨Z717,(R (R Z6914 u82 82) u116 116),Z717,Z717⟩,Z2368,Z3591,(R (R (R Z5599 u91 91) u96 96) u102 102)⟩,⟨⟨(R u88 Z1165 88),Z7168,(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u49 Z2609 49),Z3823,(R Z6022 u68 68)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6276 u44 44) u83 83),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1873,(R (R Z7841 u116 116) u122 122),Z1873,Z1873⟩,(R u63 Z3140 63),Z4628⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6700 u122 122),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z2204,Z3351,(R (R (R Z5316 u22 22) u86 86) u96 96)⟩,⟨⟨(R u79 Z749 79),(R Z7011 u44 44),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u127 (R u79 Z2437 79) 127),Z3641,(R Z5747 u96 96)⟩,⟨⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z7246 u82 82),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,(R u113 Z2727 113),Z3866,Z6070⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z6146,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1510,(R Z7366 u83 83),Z1510,Z1510⟩,(R (R Z2805 u86 86) u102 102),(R Z4098 u76 76)⟩,⟨⟨Z300,Z6526,Z300,Z300⟩,Z1944,Z3213,(R (R Z4794 u22 22) u86 86)⟩,⟨⟨(R u79 Z647 79),(R (R Z6753 u68 68) u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2319,Z3451,(R (R (R Z5369 u22 22) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7048 u44 44) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 (R Z2524 u33 33) 49),Z3706,Z5882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6176 u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7726 u44 44) u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u104 (R u88 Z2901 88) 104),(R (R (R Z4280 u22 22) u86 86) u102 102)⟩,⟨⟨(R u88 Z393 88),Z6616,(R u88 Z393 88),(R u88 Z393 88)⟩,(R u104 Z2064 104),(R u127 Z3252 127),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102)⟩,⟨⟨Z702,(R (R Z6883 u68 68) u122 122),Z702,Z702⟩,Z2353,Z3505,(R (R (R Z5399 u22 22) u86 86) u106 106)⟩,⟨⟨Z1069,Z7148,Z1069,Z1069⟩,(R u49 Z2545 49),Z3761,(R Z5970 u68 68)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z6230 u82 82) u122 122),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1783,(R (R Z7811 u44 44) u122 122),Z1783,Z1783⟩,(R u63 Z3023 63),(R (R Z4436 u91 91) u102 102)⟩,⟨⟨(R u65 Z441 65),(R Z6674 u44 44),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u34 Z2141 34),(R u63 Z3274 63),(R (R Z5084 u22 22) u86 86)⟩,⟨⟨Z721,(R (R Z6931 u83 83) u122 122),Z721,Z721⟩,Z2384,Z3613,(R (R Z5634 u91 91) u106 106)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R Z7172 u122 122),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R (R Z2645 u83 83) u116 116),Z3831,Z6030⟩⟩,⟨⟨⟨Z247,(R Z6288 u83 83),Z247,Z247⟩,⟨(R Z1893 u33 33),(R (R (R Z7847 u44 44) u116 116) u122 122),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u127 Z3154 127),Z4696⟩,⟨⟨(R u15 Z518 15),(R (R Z6707 u116 116) u122 122),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2217,Z3359,(R (R (R (R Z5343 u22 22) u86 86) u91 91) u102 102)⟩,⟨⟨(R u79 Z757 79),(R Z7015 u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2454,Z3649,(R Z5791 u102 102)⟩,⟨⟨(R Z1364 u28 28),(R (R Z7267 u44 44) u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u113 Z2738 113),Z3876,(R Z6082 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6151 u44 44),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1523 u26 26),(R Z7393 u83 83),(R Z1523 u26 26),(R Z1523 u26 26)⟩,(R u63 Z2826 63),(R Z4156 u102 102)⟩,⟨⟨(R u79 Z340 79),Z6579,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1990,Z3223,(R Z4842 u106 106)⟩,⟨⟨(R u79 Z658 79),(R Z6810 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2339,Z3463,(R (R (R Z5382 u22 22) u86 86) u102 102)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z7062 u83 83),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,(R u113 Z2528 113),Z3733,Z5922⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z6204 u82 82),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1630 u24 24),(R Z7730 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2932 49),(R (R Z4294 u22 22) u86 86)⟩,⟨⟨Z406,Z6623,Z406,Z406⟩,(R u104 (R u100 Z2075 100) 104),(R u127 Z3261 127),(R (R (R Z4949 u22 22) u76 76) u86 86)⟩,⟨⟨Z708,Z6893,Z708,Z708⟩,Z2359,Z3521,(R (R Z5408 u22 22) u86 86)⟩,⟨⟨(R Z1074 u86 86),(R Z7158 u44 44),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 (R u34 Z2549 34) 49),Z3765,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6242 u83 83),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7815 u116 116),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u127 Z3061 127),(R Z4506 u124 124)⟩,⟨⟨(R u65 Z450 65),(R Z6682 u44 44),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u34 Z2145 34),(R (R Z3316 u96 96) u124 124),(R Z5144 u96 96)⟩,⟨⟨(R u15 Z732 15),Z6984,(R u15 Z732 15),(R u15 Z732 15)⟩,(R Z2397 u106 106),Z3618,Z5698⟩,⟨⟨(R Z1259 u26 26),(R (R Z7186 u82 82) u83 83),(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2700,Z3847,(R Z6035 u82 82)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z6316,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1919 u102 102),(R Z7851 u122 122),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3166 127),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z531 15),(R (R Z6714 u68 68) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2225,Z3380,(R (R (R Z5349 u22 22) u86 86) u91 91)⟩,⟨⟨(R u15 Z761 15),(R Z7029 u44 44),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2479 u40 40) u44 44),Z3670,(R (R Z5799 u102 102) u106 106)⟩,⟨⟨Z1454,(R Z7279 u82 82),Z1454,Z1454⟩,(R u113 Z2745 113),Z3886,Z6094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6158 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1536,Z7608,Z1536,Z1536⟩,(R u127 Z2850 127),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R u79 Z346 79),Z6588,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u104 Z2004 104),Z3227,(R (R Z4874 u102 102) u124 124)⟩,⟨⟨Z676,(R Z6861 u68 68),Z676,Z676⟩,Z2344,Z3489,(R (R (R Z5387 u22 22) u86 86) u102 102)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z7119,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u113 Z2534 113),Z3739,Z5947⟩⟩,⟨⟨⟨Z88,(R (R Z6216 u44 44) u82 82),Z88,Z88⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7796 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2956 113),(R (R Z4302 u22 22) u86 86)⟩,⟨⟨(R u1 Z415 1),(R Z6655 u44 44),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2096,(R u63 Z3266 63),(R (R (R Z5003 u76 76) u96 96) u102 102)⟩,⟨⟨Z713,(R (R Z6901 u82 82) u83 83),Z713,Z713⟩,Z2363,Z3559,(R (R Z5414 u22 22) u86 86)⟩,⟨⟨Z1142,(R Z7163 u44 44),Z1142,Z1142⟩,Z2594,Z3799,(R Z6014 u68 68)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6264 u83 83),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1817,(R Z7835 u44 44),Z1817,Z1817⟩,(R (R Z3094 u28 28) u44 44),(R Z4600 u102 102)⟩,⟨⟨(R Z483 u26 26),(R (R Z6688 u44 44) u122 122),(R Z483 u26 26),(R Z483 u26 26)⟩,Z2155,Z3323,Z5166⟩,⟨⟨(R u79 Z744 79),(R Z6989 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3633,(R (R (R Z5723 u96 96) u102 102) u124 124)⟩,⟨⟨(R u92 (R u90 Z1315 90) 92),(R Z7239 u82 82),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,(R u49 Z2713 49),Z3860,Z6050⟩⟩,⟨⟨⟨Z275,Z6342,Z275,Z275⟩,(R u34 Z1929 34),Z3190,(R (R Z4752 u22 22) u86 86)⟩,⟨⟨Z567,(R Z6727 u68 68),Z567,Z567⟩,(R u100 Z2273 100),Z3399,(R (R Z5359 u22 22) u86 86)⟩,⟨⟨(R u15 Z765 15),(R Z7033 u122 122),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u104 Z2497 104),Z3680,(R Z5822 u106 106)⟩,⟨⟨Z1492,(R (R (R Z7284 u44 44) u82 82) u116 116),Z1492,Z1492⟩,Z2774,Z4002,(R Z6104 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6135,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1500,(R (R Z7290 u82 82) u116 116),Z1500,Z1500⟩,(R (R Z2802 u86 86) u102 102),(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z6430 u44 44),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,(R u34 Z1941 34),Z3200,(R (R (R Z4790 u22 22) u86 86) u102 102)⟩,⟨⟨(R u15 Z634 15),(R (R Z6743 u44 44) u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2303,Z3420,(R (R (R Z5365 u22 22) u86 86) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z7042 u82 82),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R u49 Z2514 49),Z3697,(R Z5849 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z6170 u82 82) u83 83),Z35,Z35⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7718 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2883 u24 24) u40 40),(R (R (R Z4270 u22 22) u86 86) u96 96)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6610 u44 44),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u104 (R u100 Z2061 100) 104),(R u127 Z3249 127),(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z688,(R (R (R Z6877 u44 44) u68 68) u122 122),Z688,Z688⟩,Z2350,Z3498,(R (R Z5396 u22 22) u86 86)⟩,⟨⟨(R Z1046 u22 22),(R Z7125 u116 116),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u49 Z2542 49),Z3758,(R (R Z5962 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6226 u82 82),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z7808 u44 44),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,(R Z2989 u26 26),(R (R Z4312 u22 22) u86 86)⟩,⟨⟨(R u65 Z434 65),Z6668,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z2133 u106 106),(R u63 Z3271 63),(R (R (R Z5079 u22 22) u86 86) u102 102)⟩,⟨⟨Z718,(R Z6915 u82 82),Z718,Z718⟩,Z2369,Z3602,(R (R (R Z5601 u91 91) u96 96) u106 106)⟩,⟨⟨(R Z1181 u83 83),(R Z7169 u122 122),(R Z1181 u83 83),(R Z1181 u83 83)⟩,(R u49 Z2610 49),Z3826,(R Z6023 u68 68)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6278 u83 83),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1879,(R Z7842 u122 122),Z1879,Z1879⟩,(R u127 Z3151 127),(R Z4664 u106 106)⟩,⟨⟨Z512,(R Z6702 u116 116),Z512,Z512⟩,(R Z2210 u44 44),Z3352,(R (R Z5323 u22 22) u86 86)⟩,⟨⟨(R u79 Z750 79),Z7012,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3642,(R (R Z5748 u96 96) u124 124)⟩,⟨⟨Z1355,(R (R Z7247 u82 82) u122 122),Z1355,Z1355⟩,(R u113 Z2731 113),Z3868,Z6071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6147,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1516,(R Z7368 u83 83),Z1516,Z1516⟩,(R u63 Z2814 63),(R Z4100 u76 76)⟩,⟨⟨(R u15 Z308 15),(R Z6530 u122 122),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1948 u40 40),Z3217,(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2326,Z3456,(R (R (R Z5370 u22 22) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7050 u82 82) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u113 Z2525 113),Z3719,(R Z5886 u82 82)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6182 u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7727 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2912,(R (R Z4282 u22 22) u86 86)⟩,⟨⟨(R u104 Z394 104),(R Z6617 u116 116),(R u104 Z394 104),(R u104 Z394 104)⟩,(R u104 Z2066 104),(R u127 Z3253 127),(R (R (R Z4944 u22 22) u76 76) u86 86)⟩,⟨⟨Z704,(R Z6884 u82 82),Z704,Z704⟩,Z2354,Z3506,(R (R (R Z5400 u22 22) u86 86) u106 106)⟩,⟨⟨(R Z1070 u86 86),(R Z7149 u116 116),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u49 Z2546 49),Z3762,(R Z5978 u68 68)⟩⟩,⟨⟨⟨Z152,(R (R Z6231 u82 82) u122 122),Z152,Z152⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7812 u116 116),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u63 Z3024 63),(R Z4452 u91 91)⟩,⟨⟨(R u65 Z446 65),(R Z6675 u44 44),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2142,(R u127 Z3292 127),(R (R Z5085 u22 22) u86 86)⟩,⟨⟨Z722,(R Z6941 u44 44),Z722,Z722⟩,Z2390,Z3615,(R (R Z5656 u96 96) u106 106)⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z7177 u82 82) u83 83),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,Z2652,Z3832,Z6031⟩⟩,⟨⟨⟨Z249,(R (R Z6290 u83 83) u122 122),Z249,Z249⟩,⟨(R Z1894 u33 33),(R (R Z7848 u44 44) u122 122),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u127 Z3163 127),Z4700⟩,⟨⟨(R u15 Z519 15),(R Z6710 u122 122),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2218,Z3372,(R (R (R (R Z5345 u22 22) u86 86) u91 91) u106 106)⟩,⟨⟨Z758,(R Z7022 u44 44),Z758,Z758⟩,(R (R Z2475 u40 40) u44 44),Z3651,(R (R Z5796 u102 102) u106 106)⟩,⟨⟨(R Z1366 u28 28),(R Z7268 u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u113 Z2739 113),Z3880,(R Z6083 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6154,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z7395 u83 83) u116 116),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u127 Z2840 127),Z4160⟩,⟨⟨(R u79 Z341 79),Z6580,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1999 u40 40),(R Z3224 u122 122),(R (R Z4852 u96 96) u106 106)⟩,⟨⟨(R u79 Z660 79),(R Z6816 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2340,Z3465,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z7063 u44 44) u83 83),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,(R u113 Z2529 113),Z3735,Z5930⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z6210 u82 82),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1631 u24 24) u28 28),Z7785,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u113 Z2952 113),(R (R Z4296 u22 22) u86 86)⟩,⟨⟨(R u1 Z408 1),(R Z6626 u122 122),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u104 Z2076 104),(R u127 Z3263 127),(R (R (R Z4951 u22 22) u76 76) u86 86)⟩,⟨⟨Z710,(R Z6896 u44 44),Z710,Z710⟩,Z2360,Z3543,(R (R Z5411 u22 22) u86 86)⟩,⟨⟨Z1075,Z7159,Z1075,Z1075⟩,(R u49 Z2550 49),Z3773,(R (R Z6010 u44 44) u68 68)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6250 u83 83),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u100 Z1796 100),(R (R Z7816 u116 116) u122 122),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z3068 u91 91) u124 124),Z4512⟩,⟨⟨(R u65 Z452 65),(R Z6683 u44 44),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2146,Z3317,(R (R Z5158 u102 102) u106 106)⟩,⟨⟨(R u15 Z741 15),Z6986,(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z2399 u102 102) u106 106),Z3619,(R Z5700 u124 124)⟩,⟨⟨(R Z1260 u26 26),(R (R Z7197 u44 44) u82 82),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2706 49),Z3848,(R Z6038 u83 83)⟩⟩,⟨⟨⟨Z269,Z6328,Z269,Z269⟩,⟨(R Z1920 u102 102),(R (R Z7852 u116 116) u122 122),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3177,(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u79 Z551 79),(R Z6720 u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2229,Z3392,(R (R (R Z5352 u22 22) u86 86) u96 96)⟩,⟨⟨(R u15 Z762 15),(R (R Z7030 u44 44) u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u104 Z2491 104),Z3672,(R Z5807 u102 102)⟩,⟨⟨Z1471,(R Z7281 u82 82),Z1471,Z1471⟩,Z2753,(R Z3922 u91 91),Z6095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6163,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1545 90),(R Z7609 u116 116),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u127 Z2852 127),(R (R (R Z4262 u22 22) u86 86) u91 91)⟩,⟨⟨Z353,(R Z6591 u116 116),Z353,Z353⟩,(R u104 Z2006 104),(R Z3228 u122 122),(R Z4876 u106 106)⟩,⟨⟨Z679,(R (R Z6862 u68 68) u122 122),Z679,Z679⟩,Z2345,Z3491,(R (R (R (R Z5388 u22 22) u86 86) u102 102) u124 124)⟩,⟨⟨(R Z940 u20 20),Z7120,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u113 Z2535 113),Z3741,(R Z5954 u68 68)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6218 u82 82),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u34 Z1729 34),(R Z7803 u44 44),(R u34 Z1729 34),(R u34 Z1729 34)⟩,(R u113 Z2958 113),(R (R Z4304 u22 22) u86 86)⟩,⟨⟨(R u1 Z421 1),Z6660,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z2104 u33 33),(R u63 Z3267 63),(R (R Z5008 u76 76) u96 96)⟩,⟨⟨Z714,(R Z6906 u82 82),Z714,Z714⟩,Z2365,Z3560,(R (R (R Z5415 u22 22) u86 86) u124 124)⟩,⟨⟨(R Z1151 u24 24),(R (R Z7164 u44 44) u116 116),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u49 Z2597 49),Z3800,(R Z6015 u68 68)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6270 u83 83),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z7836 u44 44) u122 122),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R (R Z3096 u28 28) u44 44),(R Z4612 u102 102)⟩,⟨⟨(R Z484 u26 26),(R Z6690 u116 116),(R Z484 u26 26),(R Z484 u26 26)⟩,(R u34 Z2156 34),Z3324,(R Z5173 u106 106)⟩,⟨⟨(R u79 Z746 79),Z6990,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3635,(R (R Z5725 u96 96) u106 106)⟩,⟨⟨(R u92 (R u90 Z1317 90) 92),(R (R Z7243 u44 44) u82 82),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,(R u49 Z2717 49),Z3861,Z6051⟩⟩,⟨⟨⟨Z284,Z6344,Z284,Z284⟩,(R u34 Z1930 34),Z3194,(R Z4757 u96 96)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z6729 u68 68),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R (R Z2291 u76 76) u106 106) u124 124),Z3412,(R (R Z5360 u22 22) u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z7034 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u104 Z2498 104),Z3682,Z5824⟩,⟨⟨Z1494,(R (R Z7285 u44 44) u82 82),Z1494,Z1494⟩,(R Z2775 u22 22),(R Z4016 u102 102),(R Z6106 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6139,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1503,(R (R (R Z7291 u82 82) u116 116) u122 122),Z1503,Z1503⟩,(R (R Z2803 u86 86) u102 102),(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z6514 u44 44),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u34 Z1942 34),Z3211,(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u79 Z645 79),(R Z6746 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2304,Z3434,(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7044 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2515 49),Z3703,(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6172 u82 82) u83 83),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7719,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2884 u24 24) u40 40),(R (R (R Z4272 u22 22) u86 86) u96 96)⟩,⟨⟨(R u88 Z382 88),(R Z6611 u44 44),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u104 (R u100 Z2062 100) 104),(R u127 Z3250 127),(R Z4917 u76 76)⟩,⟨⟨Z694,(R Z6879 u68 68),Z694,Z694⟩,Z2351,Z3500,(R (R (R Z5397 u22 22) u86 86) u106 106)⟩,⟨⟨(R Z1048 u22 22),Z7126,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2543 49),Z3759,(R (R Z5963 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6227 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z7809 u44 44) u116 116),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R Z2990 u26 26),(R Z4336 u102 102)⟩,⟨⟨(R u65 Z437 65),(R Z6670 u122 122),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z2134 u106 106),(R u63 Z3272 63),(R (R Z5080 u22 22) u86 86)⟩,⟨⟨Z719,(R (R Z6916 u82 82) u122 122),Z719,Z719⟩,Z2377,Z3603,(R (R Z5604 u91 91) u96 96)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z7170 u116 116),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u113 Z2632 113),Z3829,(R (R Z6026 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6282 u83 83) u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1885,(R Z7844 u44 44),Z1885,Z1885⟩,(R u127 Z3152 127),(R Z4672 u106 106)⟩,⟨⟨(R u15 Z513 15),(R Z6703 u116 116),(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z2212 u44 44),Z3353,(R (R (R Z5340 u22 22) u86 86) u91 91)⟩,⟨⟨(R u79 Z751 79),(R Z7013 u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3644,(R (R Z5750 u96 96) u124 124)⟩,⟨⟨Z1356,(R Z7263 u82 82),Z1356,Z1356⟩,(R u113 Z2732 113),Z3874,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6148,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z7387 u83 83) u122 122),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,(R u63 Z2815 63),(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u15 Z309 15),Z6571,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1977,Z3218,(R (R Z4798 u22 22) u86 86)⟩,⟨⟨(R u79 Z656 79),(R (R Z6762 u68 68) u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2329,Z3458,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7051 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2526 113),Z3721,(R Z5887 u82 82)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6190 u82 82),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1627 u24 24) u28 28),Z7728,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u49 Z2920 49),(R (R Z4284 u22 22) u86 86)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z6618 u116 116),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R u104 (R u100 Z2073 100) 104),(R u127 Z3254 127),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106)⟩,⟨⟨Z705,(R Z6885 u83 83),Z705,Z705⟩,Z2355,Z3517,(R (R (R (R Z5401 u22 22) u86 86) u106 106) u124 124)⟩,⟨⟨(R Z1071 u86 86),Z7150,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u49 (R u34 Z2547 34) 49),Z3763,(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6232 u82 82) u122 122),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1787 u33 33) u36 36),Z7813,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u63 Z3025 63),(R Z4456 u91 91)⟩,⟨⟨(R u65 Z447 65),(R (R Z6678 u44 44) u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2143,(R u127 Z3293 127),(R (R (R Z5086 u22 22) u86 86) u124 124)⟩,⟨⟨Z723,(R Z6966 u44 44),Z723,Z723⟩,(R (R Z2395 u102 102) u106 106),Z3616,(R Z5680 u106 106)⟩,⟨⟨Z1235,(R (R Z7179 u82 82) u83 83),Z1235,Z1235⟩,(R (R Z2670 u20 20) u36 36),Z3842,Z6032⟩⟩,⟨⟨⟨Z262,(R (R Z6292 u83 83) u122 122),Z262,Z262⟩,⟨(R Z1896 u33 33),(R Z7849 u116 116),(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R u127 Z3164 127),Z4708⟩,⟨⟨(R u15 Z524 15),(R Z6712 u122 122),(R u15 Z524 15),(R u15 Z524 15)⟩,Z2219,Z3375,(R (R (R Z5346 u22 22) u86 86) u91 91)⟩,⟨⟨(R u15 Z759 15),Z7023,(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R Z2476 u40 40) u44 44),Z3661,(R (R Z5797 u102 102) u106 106)⟩,⟨⟨Z1447,(R Z7270 u82 82),Z1447,Z1447⟩,(R u113 Z2743 113),Z3881,Z6087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6155,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1532 90),(R (R Z7397 u83 83) u122 122),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u127 Z2841 127),(R Z4164 u106 106)⟩,⟨⟨(R u79 Z343 79),(R Z6583 u44 44),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z2001 u40 40),(R Z3225 u122 122),(R Z4855 u96 96)⟩,⟨⟨Z669,(R Z6837 u68 68),Z669,Z669⟩,Z2342,Z3467,(R (R (R Z5384 u22 22) u86 86) u102 102)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z7066 u83 83),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R u113 Z2530 113),Z3737,(R Z5935 u44 44)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6212 u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7792,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2953 113),(R (R Z4298 u22 22) u86 86)⟩,⟨⟨(R u1 Z411 1),(R Z6628 u122 122),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u104 (R Z2080 u102 102) 104),Z3264,(R (R Z4991 u76 76) u96 96)⟩,⟨⟨Z711,(R Z6898 u116 116),Z711,Z711⟩,Z2361,Z3553,(R (R Z5412 u22 22) u86 86)⟩,⟨⟨Z1129,(R Z7160 u116 116),Z1129,Z1129⟩,(R u49 (R u34 Z2551 34) 49),Z3774,(R (R Z6011 u44 44) u68 68)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6258 u83 83),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u100 Z1798 100),(R Z7817 u122 122),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z3073,(R Z4592 u102 102)⟩,⟨⟨Z459,(R (R Z6686 u44 44) u122 122),Z459,Z459⟩,(R u34 Z2153 34),Z3318,(R Z5160 u102 102)⟩,⟨⟨(R u79 Z742 79),(R Z6987 u44 44),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2400 u102 102) u106 106),Z3620,(R (R (R Z5718 u96 96) u102 102) u106 106)⟩,⟨⟨(R u90 Z1268 90),(R (R Z7222 u44 44) u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u49 Z2707 49),Z3849,Z6042⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z6330 u44 44),(R Z270 u22 22),(R Z270 u22 22)⟩,(R Z1922 u102 102),Z3182,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u79 Z556 79),(R Z6723 u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2235,Z3395,(R (R (R Z5354 u22 22) u86 86) u102 102)⟩,⟨⟨(R u15 Z763 15),(R Z7031 u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2493,Z3674,(R (R Z5812 u102 102) u124 124)⟩,⟨⟨Z1490,(R (R Z7282 u82 82) u122 122),Z1490,Z1490⟩,Z2756,(R (R Z3986 u22 22) u86 86),(R Z6098 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6164,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1550 u86 86) u96 96),Z7708,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,Z2855,(R (R (R Z4264 u22 22) u86 86) u91 91)⟩,⟨⟨Z354,Z6595,Z354,Z354⟩,(R u104 Z2007 104),(R Z3229 u122 122),(R Z4883 u106 106)⟩,⟨⟨Z682,(R Z6870 u68 68),Z682,Z682⟩,Z2347,Z3493,(R (R (R Z5389 u22 22) u86 86) u102 102)⟩,⟨⟨(R Z941 u20 20),Z7122,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u113 Z2536 113),Z3745,(R Z5955 u68 68)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6219 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),Z7804,(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,Z2968,(R (R (R Z4306 u22 22) u86 86) u124 124)⟩,⟨⟨(R u1 Z423 1),(R Z6662 u116 116),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z2108 u33 33),(R u63 Z3268 63),(R (R Z5038 u76 76) u106 106)⟩,⟨⟨Z715,(R Z6911 u82 82),Z715,Z715⟩,Z2366,Z3575,(R (R Z5416 u22 22) u86 86)⟩,⟨⟨(R u88 Z1158 88),(R Z7165 u44 44),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u49 Z2598 49),Z3810,(R (R Z6018 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6272 u83 83),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116),(R Z7837 u116 116),(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116),(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116)⟩,(R u63 Z3128 63),(R Z4620 u102 102)⟩,⟨⟨(R u90 Z491 90),Z6695,(R u90 Z491 90),(R u90 Z491 90)⟩,Z2189,Z3326,(R Z5174 u106 106)⟩,⟨⟨(R u79 Z747 79),(R Z6991 u122 122),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3637,(R (R Z5734 u96 96) u106 106)⟩,⟨⟨(R u90 Z1320 90),(R Z7244 u82 82),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u49 Z2718 49),Z3863,Z6058⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z6346 u122 122),(R Z294 u86 86),(R Z294 u86 86)⟩,(R u34 Z1931 34),Z3195,(R Z4761 u106 106)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z6731 u68 68) u82 82),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z2295,Z3413,(R (R (R Z5361 u22 22) u86 86) u124 124)⟩,⟨⟨(R u15 Z767 15),(R (R Z7035 u116 116) u122 122),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2503,Z3684,Z5828⟩,⟨⟨Z1495,(R (R (R Z7286 u44 44) u82 82) u122 122),Z1495,Z1495⟩,(R Z2776 u22 22),Z4020,(R Z6108 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6140,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1504,(R (R Z7292 u82 82) u122 122),Z1504,Z1504⟩,(R (R Z2804 u86 86) u102 102),(R Z4092 u76 76)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z6522 u116 116),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,(R u34 Z1943 34),Z3212,(R (R (R Z4792 u22 22) u86 86) u106 106)⟩,⟨⟨(R u79 Z646 79),(R (R Z6747 u68 68) u122 122),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2318,Z3437,(R (R (R Z5368 u22 22) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7047 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2518 49),Z3704,(R Z5875 u68 68)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z6174 u82 82),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7720 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u104 Z2899 104),(R (R (R Z4278 u22 22) u86 86) u102 102)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6615,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R u104 (R u100 Z2063 100) 104),(R u127 Z3251 127),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96)⟩,⟨⟨Z695,(R (R Z6880 u68 68) u122 122),Z695,Z695⟩,Z2352,Z3501,(R (R (R Z5398 u22 22) u86 86) u106 106)⟩,⟨⟨Z1064,Z7143,Z1064,Z1064⟩,(R u49 (R u34 Z2544 34) 49),Z3760,(R (R Z5964 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6228 u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1765,(R Z7810 u44 44),Z1765,Z1765⟩,(R u63 Z3019 63),(R Z4422 u91 91)⟩,⟨⟨(R u65 Z440 65),(R Z6672 u122 122),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2135,(R u63 Z3273 63),(R (R (R Z5081 u22 22) u86 86) u106 106)⟩,⟨⟨Z720,(R Z6928 u83 83),Z720,Z720⟩,Z2378,Z3604,(R (R Z5619 u91 91) u102 102)⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z7171 u116 116) u122 122),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u113 Z2634 113),Z3830,(R (R Z6027 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6286 u83 83),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1892 u33 33),(R (R Z7845 u44 44) u122 122),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u127 Z3153 127),Z4684⟩,⟨⟨(R u15 Z517 15),(R (R Z6706 u116 116) u122 122),(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z2214 u44 44),Z3357,(R (R (R (R Z5341 u22 22) u86 86) u91 91) u96 96)⟩,⟨⟨(R u79 Z754 79),Z7014,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3645,(R (R Z5789 u102 102) u106 106)⟩,⟨⟨(R Z1363 u28 28),(R Z7266 u82 82),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u113 Z2733 113),Z3875,Z6079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6150 u44 44),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z7391 u44 44) u83 83) u122 122),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,(R u63 Z2820 63),(R (R Z4128 u22 22) u86 86)⟩,⟨⟨(R u15 Z320 15),Z6572,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1989,Z3219,(R (R Z4831 u91 91) u106 106)⟩,⟨⟨(R u79 Z657 79),(R Z6785 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2330,Z3460,(R (R (R Z5372 u22 22) u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7052 u82 82) u122 122),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2527 113),Z3722,(R Z5891 u83 83)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6202 u82 82),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z7729 u122 122),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R u49 Z2921 49),(R (R (R Z4288 u22 22) u86 86) u106 106)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z6619 u116 116),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,(R u104 (R u100 Z2074 100) 104),(R u127 Z3256 127),(R (R (R Z4948 u22 22) u76 76) u86 86)⟩,⟨⟨Z706,Z6890,Z706,Z706⟩,Z2357,Z3519,(R (R (R Z5402 u22 22) u86 86) u106 106)⟩,⟨⟨(R Z1072 u86 86),(R Z7151 u122 122),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u49 Z2548 49),Z3764,(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6234 u83 83),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7814 u122 122),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u63 Z3037 63),(R Z4470 u96 96)⟩,⟨⟨(R u65 Z449 65),(R (R Z6680 u44 44) u116 116),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u34 Z2144 34),(R u127 Z3298 127),(R Z5131 u106 106)⟩,⟨⟨(R u15 Z731 15),Z6967,(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z2396 u102 102) u106 106),Z3617,(R Z5692 u106 106)⟩,⟨⟨(R Z1257 u26 26),(R (R (R Z7183 u44 44) u82 82) u83 83),(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R (R Z2671 u20 20) u36 36),Z3845,(R Z6034 u82 82)⟩⟩,⟨⟨⟨Z265,Z6306,Z265,Z265⟩,⟨(R Z1918 u102 102),(R (R Z7850 u116 116) u122 122),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3165 127),(R Z4733 u76 76)⟩,⟨⟨(R u15 Z525 15),(R Z6713 u68 68),(R u15 Z525 15),(R u15 Z525 15)⟩,Z2224,Z3378,(R (R (R Z5348 u22 22) u86 86) u91 91)⟩,⟨⟨(R u15 Z760 15),(R Z7027 u44 44),(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2477 u44 44),Z3665,(R (R Z5798 u102 102) u106 106)⟩,⟨⟨Z1452,(R (R Z7271 u82 82) u122 122),Z1452,Z1452⟩,(R u113 Z2744 113),Z3885,(R Z6090 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6156,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1533 90),Z7464,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u127 Z2847 127),Z4188⟩,⟨⟨(R u79 Z344 79),Z6587,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z2002 u40 40),(R Z3226 u122 122),(R (R Z4869 u102 102) u106 106)⟩,⟨⟨Z671,(R (R Z6838 u68 68) u122 122),Z671,Z671⟩,Z2343,Z3488,(R (R (R Z5386 u22 22) u86 86) u102 102)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z7067 u83 83) u122 122),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u113 Z2532 113),Z3738,(R Z5943 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),(R (R Z6214 u44 44) u82 82),(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7793 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2955 113),(R (R Z4300 u22 22) u86 86)⟩,⟨⟨(R u1 Z414 1),(R Z6654 u44 44),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2084,(R u63 Z3265 63),(R Z4998 u76 76)⟩,⟨⟨Z712,Z6899,Z712,Z712⟩,Z2362,Z3557,(R (R (R Z5413 u22 22) u86 86) u124 124)⟩,⟨⟨Z1141,(R Z7162 u122 122),Z1141,Z1141⟩,(R (R (R (R Z2593 u82 82) u98 98) u116 116) u122 122),Z3794,(R (R Z6012 u44 44) u68 68)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6262 u83 83),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u100 Z1799 100),(R Z7833 u44 44),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3082,(R (R Z4596 u102 102) u106 106)⟩,⟨⟨Z472,(R (R Z6687 u44 44) u122 122),Z472,Z472⟩,(R u34 Z2154 34),Z3320,(R Z5161 u102 102)⟩,⟨⟨(R u79 Z743 79),Z6988,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2401,Z3632,(R (R Z5721 u96 96) u102 102)⟩,⟨⟨(R Z1287 u91 91),(R Z7225 u82 82),(R Z1287 u91 91),(R Z1287 u91 91)⟩,(R u49 Z2712 49),Z3854,Z6043⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z6338 u116 116),(R Z272 u22 22),(R Z272 u22 22)⟩,Z1923,Z3188,(R Z4747 u76 76)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z6726 u44 44) u68 68),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z2237,Z3397,(R (R (R Z5356 u22 22) u86 86) u106 106)⟩,⟨⟨(R u15 Z764 15),Z7032,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u104 Z2494 104),Z3675,(R (R Z5814 u102 102) u124 124)⟩,⟨⟨Z1491,(R (R Z7283 u44 44) u82 82),Z1491,Z1491⟩,Z2767,(R (R Z3988 u22 22) u86 86),(R Z6102 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6166 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1553,(R Z7709 u116 116),Z1553,Z1553⟩,Z2859,(R (R Z4266 u22 22) u86 86)⟩,⟨⟨Z364,(R Z6599 u122 122),Z364,Z364⟩,(R u104 Z2009 104),(R u63 Z3247 63),(R Z4888 u106 106)⟩,⟨⟨Z685,(R (R Z6873 u68 68) u122 122),Z685,Z685⟩,Z2348,Z3495,(R (R (R Z5390 u22 22) u86 86) u106 106)⟩,⟨⟨Z1023,(R Z7123 u44 44),Z1023,Z1023⟩,(R u113 Z2537 113),Z3746,(R Z5958 u68 68)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6220 u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R Z7805 u116 116),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,Z2977,(R (R (R Z4308 u22 22) u86 86) u124 124)⟩,⟨⟨(R u1 Z424 1),(R Z6663 u116 116),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z2130 u106 106),(R u63 Z3269 63),(R (R Z5041 u76 76) u106 106)⟩,⟨⟨Z716,(R (R Z6912 u44 44) u82 82),Z716,Z716⟩,Z2367,Z3578,(R (R Z5587 u91 91) u96 96)⟩,⟨⟨(R u88 Z1159 88),(R (R Z7166 u44 44) u122 122),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u49 Z2607 49),Z3813,(R (R Z6019 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6274 u44 44) u83 83),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1871,(R Z7839 u122 122),Z1871,Z1871⟩,(R u63 Z3138 63),(R Z4624 u106 106)⟩,⟨⟨(R u90 Z502 90),(R Z6698 u122 122),(R u90 Z502 90),(R u90 Z502 90)⟩,Z2203,Z3328,Z5183⟩,⟨⟨(R u79 Z748 79),Z7010,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3639,(R (R (R Z5736 u96 96) u106 106) u124 124)⟩,⟨⟨(R u92 (R u90 Z1326 90) 92),(R (R Z7245 u82 82) u116 116),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,(R u49 Z2719 49),Z3864,Z6059⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z6348 u122 122),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1933,Z3196,(R (R Z4787 u22 22) u86 86)⟩,⟨⟨(R u15 Z621 15),(R Z6737 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2300,Z3417,(R (R Z5362 u22 22) u86 86)⟩,⟨⟨(R u15 Z768 15),(R Z7036 u122 122),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u49 Z2509 49),Z3686,(R Z5843 u106 106)⟩,⟨⟨Z1496,(R Z7288 u82 82),Z1496,Z1496⟩,(R Z2778 u22 22),(R (R (R Z4058 u22 22) u76 76) u86 86),Z6112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14265 ok14265)
