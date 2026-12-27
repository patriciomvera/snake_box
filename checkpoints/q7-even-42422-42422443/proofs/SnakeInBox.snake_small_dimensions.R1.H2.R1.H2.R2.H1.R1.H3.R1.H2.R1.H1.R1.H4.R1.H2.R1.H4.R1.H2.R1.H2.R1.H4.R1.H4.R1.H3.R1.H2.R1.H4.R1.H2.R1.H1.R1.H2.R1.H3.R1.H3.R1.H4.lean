import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s37033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 7453367402570055188518) (lf 57349)) (node (lf 778255) (lf 819738698689216528) (lf 778255) (lf 778255)) (node (lf 5167947789) (lf 119852807847976) (lf 5167947789) (lf 5167947789)) (node (lf 1990771) (lf 945837291984273428) (lf 1990771) (lf 1990771))) (node (node (lf 79791760605864921497911300) (lf 107214463729680) (lf 1098987168514752568) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 6641530511643681980440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164807) (lf 1080977167783411756) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 945863680263340100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 102265520603176) (lf 13892968591) (lf 13892968591)) (node (lf 135252212596902) (lf 963853888912982040) (lf 135252212596902) (lf 135252212596902)) (node (lf 14832853149) (lf 927851479636213832) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 7305712368694143107080) (lf 3260675) (lf 3260675))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 47834057990151) (lf 1134992876326453276) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 630578720997998600) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 9002902897670079692812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3309929) (lf 990885382684344362) (lf 1597575)) (node (lf 1466531) (lf 100059182333968) (lf 1466531) (lf 1466531)) (node (lf 16174932169) (lf 1117015860944044072) (lf 16174932169) (lf 16174932169)) (node (lf 16577880243) (lf 945847187588923430) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885804043) (lf 138551552344080) (lf 8117477227315245695044) (lf 2885804043)) (node (lf 131403384938639) (lf 927825091356852248) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510157849) (lf 1135043453861691436) (lf 6510157849) (lf 6510157849)) (node (lf 8255135803) (lf 1098987168514957382) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570256915) (lf 102265520603180) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 8855446045267516456984) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 8855419050058031251528) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 8560280116893024223240) (lf 3326221) (lf 3326221))) (node (node (lf 10268885140) (lf 1008916278633300040) (lf 10268885140) (lf 10268885140)) (node (lf 8486466157489704943750) (lf 102258474057768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465800) (lf 909801897895477256) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178821) (lf 765693304271880212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 565253) (lf 3195253) (lf 1098976173398360114) (lf 565253)) (node (lf 10847144912192706764806) (lf 837768490630152208) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12470512451469747699730) (lf 1008905279020367916) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028069) (lf 1098971775352168490) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559947) (lf 1008895936929988632) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945179827) (lf 1008889885857513496) (lf 133602945179827) (lf 133602945179827)) (node (lf 104575551798932480008470554) (lf 8265042163909842763828) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245789) (lf 1044956066809110620) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182836931263069331474) (lf 136352529055788) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16980074677) (lf 837755296490553372) (lf 16980074677) (lf 16980074677)) (node (lf 1892547) (lf 1135030259721961548) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 9002758782482003574796) (lf 3440925) (lf 3440925))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 14698373275) (lf 14698373275)) (node (lf 13490512009) (lf 837768490630152232) (lf 13490512009) (lf 13490512009)) (node (lf 8389484621) (lf 1004400582834143244) (lf 8389484621) (lf 8389484621)) (node (lf 3293515) (lf 945837291111645204) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 8117513246216660074546) (lf 9597689991)) (node (lf 57728185999369) (lf 117653516156944) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443482261) (lf 963880277192015916) (lf 16443482261) (lf 16443482261)) (node (lf 7986798679) (lf 122608700391480) (lf 7986798679) (lf 7986798679))) (node (node (lf 9463480452) (lf 837759151358033948) (lf 9463480452) (lf 9463480452)) (node (lf 7852171285) (lf 819738700165857304) (lf 7852171285) (lf 7852171285)) (node (lf 68725987057755) (lf 8265123228703135580212) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 666607515399782408) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 819754099167117364) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 9150395794262824747036) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 9150593984532266614870) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 891789696731381772) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230797) (lf 1080983770423492698) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314800843) (lf 1116992771199516712) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 1099000914021089292) (lf 16175194343) (lf 16175194343)) (node (lf 3211609) (lf 9003001981259928535060) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 90119) (lf 3490145) (lf 8560235097389424853030) (lf 90119)) (node (lf 1826971) (lf 981868287690473488) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 138546787221544) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 1044916484390510612) (lf 7852679219) (lf 7852679219))) (node (node (lf 110511187370117) (lf 10939367440) (lf 1098989367538040888) (lf 110511187370117)) (node (lf 368653) (lf 7895909108658213191704) (lf 368653) (lf 368653)) (node (lf 1108007568553951430) (lf 1080981565829988396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950943288) (lf 1044942872669577284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035172900632860393480) (lf 117660831105064) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 1116976278525280280) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218653) (lf 1080973869248512072) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326211) (lf 8560090965708674318344) (lf 3326211) (lf 3326211))) (node (node (lf 1677910037) (lf 981886984287633466) (lf 1677910037) (lf 1677910037)) (node (lf 98531217785703672605851654) (lf 8043744272225569259548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044840) (lf 1004384089891045384) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506487) (lf 9002920912068589207564) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597587) (lf 3260781) (lf 7748515309948968140842) (lf 1597587)) (node (lf 160532187676712) (lf 123151745089552) (lf 160532187676712) (lf 160532187676712)) (node (lf 15034073288) (lf 1135043453861691432) (lf 15034073288) (lf 15034073288)) (node (lf 2007157) (lf 1098969576328912934) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 783715955561054232) (lf 9002956971651933814852) (lf 5033517067)) (node (lf 1466419) (lf 1080947480969150488) (lf 1466419) (lf 1466419)) (node (lf 1549291054145536024) (lf 9150548926545760272430) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16980598971) (lf 990902975072010314) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 5100822572) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 85764860084252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101313244) (lf 963883575726948428) (lf 15101313244) (lf 15101313244)) (node (lf 3457297) (lf 666609714423037964) (lf 3457297) (lf 3457297))) (node (node (lf 3959660571) (lf 1117002671837872200) (lf 3959660571) (lf 3959660571)) (node (lf 40136939708425) (lf 117653515894824) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007723) (lf 990866691188293640) (lf 1007723) (lf 1007723)) (node (lf 3293509) (lf 9002776801278559600660) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 8117450195821876772914) (lf 10000375941)) (node (lf 1035923583015338118) (lf 963869282075574288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 900819985864507436) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205941) (lf 882803389875388466) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 24740957921293) (lf 1116999920173121560) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 783709903146827800) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139091) (lf 963869282075770932) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105000128732) (lf 1099005860212703327) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 86321931657363) (lf 878300895061114926) (lf 86321931657363) (lf 86321931657363)) (node (lf 2072733) (lf 963856087935975452) (lf 2072733) (lf 2072733)) (node (lf 1925283) (lf 8265105228598277226574) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 7748398199865981878284) (lf 3359007) (lf 3359007))) (node (node (lf 18143888187405) (lf 1117005970372755534) (lf 18143888187405) (lf 18143888187405)) (node (lf 128106595131529) (lf 963869282075574312) (lf 128106595131529) (lf 128106595131529)) (node (lf 7583932461) (lf 1004410478438940684) (lf 7583932461) (lf 7583932461)) (node (lf 3359055) (lf 7305793440084505690132) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 9003001997752602951730) (lf 11208351879)) (node (lf 58827831877675) (lf 138546787221520) (lf 58827831877675) (lf 58827831877675)) (node (lf 134155184259220) (lf 1117002666804314156) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130791) (lf 122609103093816) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973579) (lf 927848736091652124) (lf 1140973579) (lf 1140973579)) (node (lf 134702322573461) (lf 9150404799263056248856) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718605853) (lf 9150666023434607001652) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 8559955857719852957704) (lf 1958111) (lf 1958111))) (node (node (lf 5838675991) (lf 981891933230809140) (lf 5838675991) (lf 5838675991)) (node (lf 11953832472922519257092) (lf 7896107269240841109532) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577798375) (lf 8855446081551400173658) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 1044912086343680012) (lf 3195179) (lf 3195179))) (node (node (lf 14832345237) (lf 1080987068958376032) (lf 14832345237) (lf 14832345237)) (node (lf 981897982089117834) (lf 1008908577555300392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 801722101760671764) (lf 16040943791) (lf 16040943791)) (node (lf 3359067) (lf 801731996895559718) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 7231925411090868355114) (lf 1106053)) (node (lf 2214830105) (lf 85764859985936) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339913230) (lf 1008923970718318632) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 1004396186532397094) (lf 8255332403) (lf 8255332403))) (node (node (lf 900803497552822404) (lf 117658683621392) (lf 1044956066809086008) (lf 900803497552822404)) (node (lf 11142328850567594852366) (lf 9150287705672744402968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 1080983764853276716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712122612) (lf 909835982755938374) (lf 16712122612) (lf 16712122612))) (node (node (lf 1224996691971784712) (lf 136352529055784) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136297) (lf 9150512885654113337368) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 8043708267617806041160) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 909801896486043656) (lf 3178761) (lf 3178761))) (node (node (lf 3825410069) (lf 1116999922454822970) (lf 3825410069) (lf 3825410069)) (node (lf 127008023060679) (lf 8265123215508996046876) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 801715506838388744) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 8560280119092047478796) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 9002956957358282653738) (lf 1409359877)) (node (lf 1368103) (lf 109955994976272) (lf 1368103) (lf 1368103)) (node (lf 16107962568) (lf 1008901980485435436) (lf 16107962568) (lf 16107962568)) (node (lf 13724936103172250681396) (lf 882798991828877354) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13624254603) (lf 878304192119652376) (lf 9002920943954426413126) (lf 13624254603)) (node (lf 32439150206995) (lf 810731499300421656) (lf 32439150206995) (lf 32439150206995)) (node (lf 1549304248956157976) (lf 7896026217641687826484) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 16846250171) (lf 1098989367538212938) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 117660831105068) (lf 12013756563) (lf 12013756563)) (node (lf 12550758555) (lf 981870486713860124) (lf 12550758555) (lf 12550758555)) (node (lf 1594336947366314050) (lf 1008923970718318668) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 3195157) (lf 7748299120674179547148) (lf 3195157) (lf 3195157))) (node (node (lf 6107389979) (lf 117660831105100) (lf 6107389979) (lf 6107389979)) (node (lf 7047028805) (lf 136347495268392) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 1098953083654496264) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 7453286327881157722132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 7748524321546269409330) (lf 1543577607)) (node (lf 2751782921) (lf 1116991671687872528) (lf 2751782921) (lf 2751782921)) (node (lf 14832787653) (lf 1080963973643681836) (lf 14832787653) (lf 14832787653)) (node (lf 16443547829) (lf 990889780932476978) (lf 16443547829) (lf 16443547829))) (node (node (lf 80999653353768227677749252) (lf 89620667007004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825639475) (lf 810731500911099928) (lf 3825639475) (lf 3825639475)) (node (lf 138003407790235) (lf 1116991671688069172) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056831) (lf 6272523563778688778248) (lf 1056831) (lf 1056831))) (node (node (lf 86321931657349) (lf 107214061273134) (lf 86321931657349) (lf 86321931657349)) (node (lf 516143) (lf 1116978477548273692) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 9298140911126400680014) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 801717703244398604) (lf 3490079) (lf 3490079))) (node (node (lf 10478164982626875818004) (lf 1008923975214694486) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 50033081294923) (lf 1116991671687872552) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441197944876) (lf 1004413776973873164) (lf 1639378441197944876) (lf 1639378441197944876)) (node (lf 3539279) (lf 9002893894868871446548) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 89620666875920) (lf 945863679390810168) (lf 13356032135)) (node (lf 10994736881380318601226) (lf 1008923970718318608) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1761367) (lf 119852807847980) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 127550328922168) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 1008895937198424092) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796967) (lf 900803493458673688) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718491165) (lf 9150548930943806783542) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067553) (lf 7231871349203642138632) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268893331) (lf 837769597188259894) (lf 10268893331) (lf 10268893331)) (node (lf 15369576645) (lf 9150485866255372320796) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 9298240000213807661152) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 7748515293456293724172) (lf 3408175) (lf 3408175))) (node (node (lf 270359) (lf 1135030264486920288) (lf 270359) (lf 270359)) (node (lf 51132458688581) (lf 927851479636181032) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 81370236256276) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490139) (lf 882796790993584166) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 882798990016839722) (lf 1597573)) (node (lf 6509830169) (lf 927827290380009488) (lf 6509830169) (lf 6509830169)) (node (lf 16040714439) (lf 1008926169741606952) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 1004410480183771174) (lf 16846332147) (lf 16846332147))) (node (node (lf 1006739467) (lf 123156241842192) (lf 7748524331441874059332) (lf 1006739467)) (node (lf 16040452267) (lf 810731499300388888) (lf 16040452267) (lf 16040452267)) (node (lf 8120885321) (lf 1117015860944044076) (lf 8120885321) (lf 8120885321)) (node (lf 8389615707) (lf 990900776048754758) (lf 8389615707) (lf 8389615707))) (node (node (lf 1812111379) (lf 98966985670700) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119897) (lf 9298122867041077215256) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 8855401035659521736776) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 1098953083654176776) (lf 3326217) (lf 3326217))) (node (node (lf 84626873552489231146975240) (lf 109964249628744) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486466157489772093634) (lf 9298167905236374257692) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052579048063176) (lf 882780300131205128) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506491) (lf 747678905762365460) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3539313) (lf 909824986230226994) (lf 106501)) (node (lf 56627600613383) (lf 123151745122320) (lf 56627600613383) (lf 56627600613383)) (node (lf 63227757748243) (lf 98961147199532) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028083) (lf 1004418177033715754) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 927848735823216664) (lf 8560280153176907939914) (lf 13624369291)) (node (lf 63225878437907) (lf 83567984345112) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398212635) (lf 837768491838160948) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615709) (lf 1044950569250971730) (lf 8389615709) (lf 8389615709))) (node (node (lf 1220629) (lf 123158389325868) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 1134992876326158364) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876163) (lf 1117012562409111628) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 6567788564747913576460) (lf 3326229) (lf 3326229))) (node (node (lf 12550627475) (lf 131954482479180) (lf 12550627475) (lf 12550627475)) (node (lf 13490512069) (lf 95662612267048) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 747674510333100044) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 9002812830075578630164) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 7748542335944778924082) (lf 4764852231)) (node (lf 57727112241161) (lf 963880277192015888) (lf 57727112241161) (lf 57727112241161)) (node (lf 14161584277) (lf 1080966172666970156) (lf 14161584277) (lf 14161584277)) (node (lf 8121147495) (lf 1098976173398679602) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017453136196747268) (lf 810737553593761820) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 8264952076524132401176) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 8043744285419708792884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 8559919828922833928200) (lf 974959) (lf 974959))) (node (node (lf 12147957909) (lf 1008913530592428078) (lf 12147957909) (lf 12147957909)) (node (lf 614467) (lf 7896017197248293535772) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 8855419057754612645974) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 8117369110137863028748) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 1117010368419266646) (lf 86322065875085) (lf 86322065875085)) (node (lf 99739700883462732043010058) (lf 927841584031383592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 1004423672578670604) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 8560199058696801173524) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926016521) (lf 13086588944) (lf 909835981346619448) (lf 40134926016521)) (node (lf 837765199679471754) (lf 1117012562409111568) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7986667591) (lf 138546787221548) (lf 7986667591) (lf 7986667591)) (node (lf 9150697582724241866934) (lf 891820484734795844) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 1134996726765027356) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 8855337958876459368472) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 1116994970222952506) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 7453250292487068925960) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 981870486714155036) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 122606687084582) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 7453376395475658784780) (lf 3162419) (lf 3162419))) (node (node (lf 221199) (lf 1135043458626453624) (lf 221199) (lf 221199)) (node (lf 51132458688525) (lf 1117002666804314152) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723048) (lf 891794096455729172) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3277149) (lf 990883183661088806) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 8560172046994641551398) (lf 90117)) (node (lf 86441664369572614215221262) (lf 900803493189845008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241755149) (lf 123151745384488) (lf 6241755149) (lf 6241755149)) (node (lf 7986913395) (lf 1004418175557320724) (lf 7986913395) (lf 7986913395))) (node (node (lf 79791760605869319544422404) (lf 100066497314832) (lf 945866977925742648) (lf 79791760605869319544422404)) (node (lf 3020251149) (lf 6715317487938654404632) (lf 3020251149) (lf 3020251149)) (node (lf 118211661586583) (lf 1117005965339246636) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131065) (lf 1004418178778546244) (lf 8121131065) (lf 8121131065))) (node (node (lf 927837190347636870) (lf 109962102112296) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 135252212596886) (lf 981868287690899480) (lf 135252212596886) (lf 135252212596886)) (node (lf 139103053766813) (lf 963880277192048712) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 7453286321284087955464) (lf 3285391) (lf 3285391))) (node (node (lf 7896026202252887867526) (lf 102265520750650) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 56630687883271) (lf 7896134290838605381660) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129453998121) (lf 1004379691844468744) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408183) (lf 7748542315054057996300) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3342697) (lf 1044928579018096682) (lf 1204363)) (node (lf 3557138473) (lf 109955994943504) (lf 3557138473) (lf 3557138473)) (node (lf 16175079631) (lf 1135030259721961512) (lf 16175079631) (lf 16175079631)) (node (lf 16846315731) (lf 1004418176765280294) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033287691) (lf 878287699444989976) (lf 8560199085085080240196) (lf 5033287691)) (node (lf 1071952929991475342) (lf 963853888912687128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8120967193) (lf 810743595539005486) (lf 8120967193) (lf 8120967193)) (node (lf 16980599027) (lf 1099000917913403462) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 109962102112300) (lf 5570453523) (lf 5570453523)) (node (lf 11584834533905444192282) (lf 9150593950447406153752) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8657838173) (lf 9150566955237920948296) (lf 8657838173) (lf 8657838173)) (node (lf 3375377) (lf 9003056017858387312648) (lf 3375377) (lf 3375377))) (node (node (lf 10268885128) (lf 1008916280780783688) (lf 10268885128) (lf 10268885128)) (node (lf 1646665) (lf 109955994976296) (lf 1646665) (lf 1646665)) (node (lf 1117024664621449416) (lf 1004413776705437704) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195205) (lf 7305676346494193844244) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 7305793456577180106802) (lf 9463472261)) (node (lf 127005875364007) (lf 900818886352863248) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668770955282) (lf 1080962874132037676) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 1099000916034355242) (lf 16980582645) (lf 16980582645))) (node (node (lf 42333143932939) (lf 1008913529116033048) (lf 42333143932939) (lf 42333143932939)) (node (lf 102816619585683) (lf 1080947480969183256) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 9150485879449511854132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 1044957723861254236) (lf 16980599029) (lf 16980599029))) (node (node (lf 10182836929063844724740) (lf 138549404860460) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16980074653) (lf 900805692213264412) (lf 16980074653) (lf 16980074653)) (node (lf 1892515) (lf 1117024657037197388) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 765688906225369100) (lf 3473693) (lf 3473693))) (node (node (lf 8043618171440365453450) (lf 1008919577168183374) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595147913) (lf 900818886352863272) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181279277) (lf 76972189745164) (lf 7181279277) (lf 7181279277)) (node (lf 3342667) (lf 990873288056438804) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 8560235103986494619698) (lf 10134560903)) (node (lf 1400875) (lf 119852807847952) (lf 1400875) (lf 1400875)) (node (lf 16443285653) (lf 981894675969933356) (lf 16443285653) (lf 16443285653)) (node (lf 7986798647) (lf 108858027065400) (lf 7986798647) (lf 7986798647))) (node (node (lf 10470137994) (lf 900827138327379996) (lf 10470137994) (lf 10470137994)) (node (lf 11363716797751741530132) (lf 7896026202248525037592) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332555816989) (lf 8855446060660679245876) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 7231790284410349322248) (lf 2056415) (lf 2056415))) (node (node (lf 1677910035) (lf 837768497676632116) (lf 1677910035) (lf 1677910035)) (node (lf 1728707) (lf 9297969746852769595420) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 9298167937122211463254) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 909804095509299212) (lf 3309863) (lf 3309863))) (node (node (lf 14832345243) (lf 1117012567442522202) (lf 14832345243) (lf 14832345243)) (node (lf 120410416439435) (lf 1135007169977434152) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 1004393986301149204) (lf 16175194319) (lf 16175194319)) (node (lf 3277145) (lf 9003056024455457079316) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 8560280133385698639910) (lf 155655)) (node (lf 1237135) (lf 1080947480969019408) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 1008919572671741992) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896979) (lf 1044957719029415956) (lf 7986896979) (lf 7986896979))) (node (node (lf 83572078723204) (lf 13086851088) (lf 990907372917112888) (lf 83572078723204)) (node (lf 1433647) (lf 8043483061248158040088) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 1117010363385823276) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 1044957722250641476) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035172900632860393480) (lf 123156241842216) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813337) (lf 1134990677303197720) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353181) (lf 1117002666804346952) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 9002812823478508863496) (lf 3350935) (lf 3350935))) (node (node (lf 2214797333) (lf 1008908582051905594) (lf 2214797333) (lf 2214797333)) (node (lf 98531217821732469624815622) (lf 8265105201110486532124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 747672311309844488) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522871) (lf 8117513225325939146764) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 8560172049193664806954) (lf 7158066364012550996100)) (node (lf 160531650772996) (lf 131948911853584) (lf 160531650772996) (lf 160531650772996)) (node (lf 16107815112) (lf 810743593928343596) (lf 16107815112) (lf 16107815112)) (node (lf 68727329415221) (lf 1099000915765919782) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9597722763) (lf 878297595049787416) (lf 8560280149878373056580) (lf 9597722763)) (node (lf 32439284441139) (lf 1116976278524985368) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248956272664) (lf 9298167915131978907694) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16846315739) (lf 1004423676739420234) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 13086851116) (lf 14161191059) (lf 14161191059)) (node (lf 12550824107) (lf 900805692213231644) (lf 12550824107) (lf 12550824107)) (node (lf 876647) (lf 981897974504865868) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 7231790286609372577804) (lf 3490065) (lf 3490065))) (node (node (lf 6107144219) (lf 1135017070347386952) (lf 6107144219) (lf 6107144219)) (node (lf 7047028807) (lf 119852807585832) (lf 7047028807) (lf 7047028807)) (node (lf 876619) (lf 1004423672310235144) (lf 876619) (lf 876619)) (node (lf 3342661) (lf 801722101290909716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 8560172053591711318066) (lf 13221601413)) (node (lf 1035927981061849222) (lf 981883680853491728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309248211) (lf 100060658843692) (lf 16309248211) (lf 16309248211)) (node (lf 16712114357) (lf 1004410480989077554) (lf 16712114357) (lf 16712114357))) (node (node (lf 42333143965709) (lf 1135014318682636312) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061900174174208146) (lf 9150368770466037219352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139083) (lf 981883680853688372) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 1099005867393450088) (lf 1056891) (lf 1056891))) (node (node (lf 99516071190675) (lf 819750800632234030) (lf 99516071190675) (lf 99516071190675)) (node (lf 138550948823196) (lf 981870486713892892) (lf 138550948823196) (lf 138550948823196)) (node (lf 1990851) (lf 9150548944137946316878) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 8117333081340843999244) (lf 3408159) (lf 3408159))) (node (node (lf 51129237020685) (lf 1135020366734786638) (lf 51129237020685) (lf 51129237020685)) (node (lf 15638012041) (lf 981883680853491752) (lf 15638012041) (lf 15638012041)) (node (lf 8389238829) (lf 891789698409218060) (lf 8389238829) (lf 8389238829)) (node (lf 3408207) (lf 7453367392674450538516) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 9003056040948131495986) (lf 13355835527)) (node (lf 10994736881380318609451) (lf 963883575726948368) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 134154513055892) (lf 1135017065582231596) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130775) (lf 122609640030264) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 963877533110681628) (lf 1140973575) (lf 1140973575)) (node (lf 16443154581) (lf 9297978751853001097240) (lf 16443154581) (lf 16443154581)) (node (lf 68725987057741) (lf 9298239976024551850036) (lf 68725987057741) (lf 68725987057741)) (node (lf 137455464202462) (lf 9002677715489687502856) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 3691175955) (lf 1008905283517022260) (lf 3691175955) (lf 3691175955)) (node (lf 11953832472922519257092) (lf 8043681221830785957916) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257863) (lf 9150593986731289870426) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 1098955282677432332) (lf 3309867) (lf 3309867))) (node (node (lf 14832345229) (lf 1117015863829921888) (lf 14832345229) (lf 14832345229)) (node (lf 1053955576127045770) (lf 1116994970222805032) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 801722103908155412) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 7231925408891845099558) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 8117369126630537445418) (lf 1138821)) (node (lf 2214830097) (lf 810733698323546128) (lf 2214830097) (lf 2214830097)) (node (lf 13893198023) (lf 1080981565829988392) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 1004400584578973734) (lf 7718199347) (lf 7718199347))) (node (node (lf 109961364447366) (lf 117660831105040) (lf 1098999263142838328) (lf 109961364447366)) (node (lf 11142328850567594819598) (lf 9297861658262689251352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272585) (lf 1117012562409111596) (lf 6510272585) (lf 6510272585)) (node (lf 16712122600) (lf 1004413780866187334) (lf 16712122600) (lf 16712122600))) (node (node (lf 1224996691971768328) (lf 138549404860456) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 8043744270026546003992) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 9150512912042392404040) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 945830694041878536) (lf 3211529) (lf 3211529))) (node (node (lf 2214797321) (lf 1135009371618508858) (lf 2214797321) (lf 2214797321)) (node (lf 118210990497927) (lf 8855419025868775440412) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803301) (lf 1004400582565707784) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 9003001976861882023948) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73733) (lf 3457393) (lf 9003056036550084984874) (lf 73733)) (node (lf 30239724216359) (lf 5100634128) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 1116988373152940076) (lf 1728595) (lf 1728595)) (node (lf 1675405039932162100) (lf 1004410480452206634) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 11476787339) (lf 900809545872900120) (lf 8560280150977884684358) (lf 11476787339)) (node (lf 63225878454323) (lf 819738698689380376) (lf 63225878454323) (lf 63225878454323)) (node (lf 1794139) (lf 8264961099116549947444) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1099000918181838922) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 119857706909740) (lf 14161240211) (lf 14161240211)) (node (lf 16845856939) (lf 1008892084880736284) (lf 16845856939) (lf 16845856939)) (node (lf 1892581) (lf 1117010363385823308) (lf 1892581) (lf 1892581)) (node (lf 3227925) (lf 8559955859918876213260) (lf 3227925) (lf 3227925))) (node (node (lf 10537361555) (lf 119859854393420) (lf 10537361555) (lf 10537361555)) (node (lf 4899512329) (lf 138546786959400) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 1099000913752653832) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 7748434233061047418900) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 8117459203021131530290) (lf 2617319431)) (node (lf 7046766631) (lf 1135006070465789968) (lf 7046766631) (lf 7046766631)) (node (lf 16443482323) (lf 1116992771199516716) (lf 16443482323) (lf 16443482323)) (node (lf 9298276040563618513076) (lf 1004423675128807474) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 81000833945388945089052676) (lf 107212853051420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638579221) (lf 7600869289869380583448) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 1135006070465986612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 630578718380752904) (lf 1007727) (lf 1007727))) (node (node (lf 10537345173) (lf 963865988708352046) (lf 10537345173) (lf 10537345173)) (node (lf 1597507) (lf 1134992876326191132) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 9150593980134220103758) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 7231925394598193938444) (lf 3522847) (lf 3522847))) (node (node (lf 10478164982626875817996) (lf 1008923977362178134) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 50032947060747) (lf 1135006070465789992) (lf 50032947060747) (lf 50032947060747)) (node (lf 1639378441600598060) (lf 945832893937762316) (lf 1639378441600598060) (lf 1639378441600598060)) (node (lf 3162451) (lf 7453376399873705295892) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 107212852920336) (lf 990899676335603768) (lf 1122313)) (node (lf 102816082649227) (lf 1117010363385823248) (lf 102816082649227) (lf 102816082649227)) (node (lf 5839151175) (lf 123151745384492) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 127558314950712) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 1008913529384468508) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855654) (lf 7896107267041817853976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839492374438441861196) (lf 9150566945342316298294) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658034801) (lf 8560036922513145774088) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268893319) (lf 900827140072210486) (lf 10268893319) (lf 10268893319)) (node (lf 13490495621) (lf 9298059818845317169180) (lf 13490495621) (lf 13490495621)) (node (lf 16577781959) (lf 9298276037806919712880) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 8117450174931155845132) (lf 3457327) (lf 3457327))) (node (node (lf 270351) (lf 1117024662070427760) (lf 270351) (lf 270351)) (node (lf 5167996997) (lf 963880277192015912) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 122605479067668) (lf 1974385) (lf 1974385)) (node (lf 3539291) (lf 891803990382542886) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 891806189405798442) (lf 1138823)) (node (lf 6509830161) (lf 1008892084880637968) (lf 6509830161) (lf 6509830161)) (node (lf 13893165199) (lf 1117012562409111592) (lf 13893165199) (lf 13893165199)) (node (lf 16443662547) (lf 1004411579695415334) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 123158389325840) (lf 8560181070686570725444) (lf 1812045835)) (node (lf 11745419407) (lf 819738698689347608) (lf 11745419407) (lf 11745419407)) (node (lf 5839069209) (lf 1135030259721961516) (lf 5839069209) (lf 5839069209)) (node (lf 8389615675) (lf 1004423676470984774) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 98960543219756) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 8265123213309972791320) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 9150548940839411433544) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 7453376393276635529224) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 927851487487967304) (lf 84122774184073) (lf 84122774184073)) (node (lf 7896134315035445444742) (lf 95660598984744) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621465828) (lf 1004410478170505224) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522875) (lf 8560036929110215540756) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 945853783786061874) (lf 4630618117)) (node (lf 56628003266567) (lf 131948911886352) (lf 56628003266567) (lf 56628003266567)) (node (lf 63228026183699) (lf 927840484519739436) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712114419) (lf 990885382885965866) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624500363) (lf 963859940656201752) (lf 9003056054142271029322) (lf 13624500363)) (node (lf 11289920813158069854226) (lf 927825091356885016) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 67626206978075) (lf 8855274923874838855732) (lf 67626206978075) (lf 67626206978075)) (node (lf 8658067573) (lf 1044957723190165586) (lf 8658067573) (lf 8658067573))) (node (node (lf 15944596496403) (lf 131952334995500) (lf 15944596496403) (lf 15944596496403)) (node (lf 1532085) (lf 783712100156801052) (lf 1532085) (lf 1532085)) (node (lf 1876131) (lf 1135026961187029068) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 747674507715854348) (lf 3408153) (lf 3408153))) (node (node (lf 14698111123) (lf 136352529055820) (lf 14698111123) (lf 14698111123)) (node (lf 128106595147973) (lf 1008901980485435432) (lf 128106595147973) (lf 128106595147973)) (node (lf 1126030764498567338) (lf 1004393985764278284) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195211) (lf 882786895388934164) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 8117477217419641045042) (lf 4764917767)) (node (lf 3825541129) (lf 981894675969933328) (lf 3825541129) (lf 3825541129)) (node (lf 16443400341) (lf 1116994970222805036) (lf 16443400341) (lf 16443400341)) (node (lf 8121147479) (lf 1099000916571226162) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017453136398098436) (lf 878300893853155356) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3825639445) (lf 8855247886883911794712) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956382669815962) (lf 8265105214304626065460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 6124985639985762959368) (lf 909407) (lf 909407))) (node (node (lf 10537312389) (lf 1116988376039227438) (lf 10537312389) (lf 10537312389)) (node (lf 680003) (lf 8043591149838238384156) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 9150566962934502342742) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 8560090967907697573900) (lf 3260709) (lf 3260709))) (node (node (lf 10537361557) (lf 1135024766928781398) (lf 10537361557) (lf 10537361557)) (node (lf 99740291179273090748661770) (lf 963870381587218472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 1044912086343999500) (lf 7449927727) (lf 7449927727)) (node (lf 3293523) (lf 9002920916466635718676) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926082057) (lf 95668450738192) (lf 945864778902454328) (lf 40134926082057)) (node (lf 1053944579064422562) (lf 1135026961187029008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5839052823) (lf 963883575726948396) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 1004411581708681284) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 9150485864056349065240) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 8265069188806141919290) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 9002776794681489833992) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 14429642899) (lf 14429642899)) (node (lf 47834058006599) (lf 1008892084881031196) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 122608700391487) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 7748524300655548481548) (lf 3326259) (lf 3326259))) (node (node (lf 778267) (lf 83565568262160) (lf 778267) (lf 778267)) (node (lf 5167996941) (lf 1135017065582231592) (lf 5167996941) (lf 5167996941)) (node (lf 16175194345) (lf 1004411578487455764) (lf 16175194345) (lf 16175194345)) (node (lf 3293533) (lf 1044926379994841126) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 8560181054193896308774) (lf 155653)) (node (lf 1269911) (lf 83567984181264) (lf 1269911) (lf 1269911)) (node (lf 12249052438445024641036) (lf 131948912148520) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255348851) (lf 990873288258060308) (lf 8255348851) (lf 8255348851))) (node (node (lf 79791760605869320014209028) (lf 102265520603152) (lf 990902974870536248) (lf 79791760605869320014209028)) (node (lf 368683) (lf 7379400274593406222360) (lf 368683) (lf 368683)) (node (lf 135804116164759) (lf 981902372551442476) (lf 135804116164759) (lf 135804116164759)) (node (lf 8658034793) (lf 990899676537126980) (lf 8658034793) (lf 8658034793))) (node (node (lf 9346855575561) (lf 10939367464) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252212498582) (lf 1008889885857775640) (lf 135252212498582) (lf 135252212498582)) (node (lf 16980386013) (lf 981894675969966152) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 7748434226463977652232) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 927843788759089210) (lf 1253401) (lf 1253401)) (node (lf 98531217821735768226848834) (lf 8265069172313467502620) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 666607515869544456) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 8117477196528920117260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3178861) (lf 1098971775351849002) (lf 1335435)) (node (lf 3020234757) (lf 5100601360) (lf 3020234757) (lf 3020234757)) (node (lf 16175079625) (lf 1117024657037197352) (lf 16175079625) (lf 16175079625)) (node (lf 16846315699) (lf 990883183862710310) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 89620398571544) (lf 9002920942854914785348) (lf 2885902347)) (node (lf 1974447) (lf 981868287690604568) (lf 1974447) (lf 1974447)) (node (lf 8120770585) (lf 9150395804158429397038) (lf 8120770585) (lf 8120770585)) (node (lf 16980599019) (lf 945866978798223434) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 109964249595948) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 9298167903037351002136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321697) (lf 9150593976835685220424) (lf 6510321697) (lf 6510321697)) (node (lf 3408145) (lf 6272559594774731063308) (lf 3408145) (lf 3408145))) (node (node (lf 10268868744) (lf 1080973874818842696) (lf 10268868744) (lf 10268868744)) (node (lf 4899528773) (lf 5100634152) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 945830694914506760) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 7748398204264028389396) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3309941) (lf 7453367409167124955186) (lf 10000343173)) (node (lf 819750800901554310) (lf 98961147199504) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698602707) (lf 1116991671687872556) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028021) (lf 122607492333618) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944059559941) (lf 1080971123154092056) (lf 15944059559941) (lf 15944059559941)) (node (lf 6863008549520194945170) (lf 1116976278525018136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 9298059832039456702516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599005) (lf 1098999263142862940) (lf 16980599005) (lf 16980599005))) (node (node (lf 10182836931262867980292) (lf 138551552344108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482909) (lf 85767007600668) (lf 1482909) (lf 1482909)) (node (lf 1990891) (lf 1135043453861691468) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 7231889365801174908940) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1286173) (lf 1286173)) (node (lf 15638012101) (lf 98961147199528) (lf 15638012101) (lf 15638012101)) (node (lf 8389533773) (lf 122604942196748) (lf 8389533773) (lf 8389533773)) (node (lf 3375437) (lf 1044916484390191124) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 9002956961756329164850) (lf 11208302727)) (node (lf 32438747504683) (lf 123151745384464) (lf 32438747504683) (lf 32438747504683)) (node (lf 134155184259268) (lf 1008916274136809516) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986667575) (lf 122608834625592) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 89620667269148) (lf 85771370446980) (lf 85771370446980)) (node (lf 12148170901) (lf 8264961083723387158552) (lf 12148170901) (lf 12148170901)) (node (lf 68725718605901) (lf 9150593965840568942644) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 7305577260705321746440) (lf 2023663) (lf 2023663))) (node (node (lf 1677910023) (lf 927848737702264884) (lf 1677910023) (lf 1677910023)) (node (lf 1613893) (lf 819740899189112860) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 9150666042126304673878) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 945832893065134092) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 1135026963804553306) (lf 10537312397) (lf 10537312397)) (node (lf 129207314768011) (lf 102259682132008) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 765693306889125908) (lf 16175194287) (lf 16175194287)) (node (lf 3293529) (lf 765703199876530214) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 9003056034351061729318) (lf 155659)) (node (lf 1826967) (lf 1116976278524854288) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339946054) (lf 1117005965339246632) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986896947) (lf 1098959680724262932) (lf 7986896947) (lf 7986896947))) (node (node (lf 900803497552822404) (lf 113260637044752) (lf 1044950569250865208) (lf 900803497552822404)) (node (lf 25841409253391) (lf 8264843990133075312664) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951382) (lf 1135024762163740716) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708437736) (lf 1098986069003329604) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1224988445433233416) (lf 123158389325864) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136309) (lf 7896134288639582126104) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266232520860) (lf 1135017065582264392) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3408135) (lf 882780298319167496) (lf 3408135) (lf 3408135))) (node (node (lf 31337759285257) (lf 1008913531397734458) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821735768159698950) (lf 9150548916650155622428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757367775272) (lf 1004393985495842824) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211577) (lf 8560235083095773691916) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1089541) (lf 3285391) (lf 9002902914162754109482) (lf 1089541)) (node (lf 160532187643908) (lf 136347495235600) (lf 160532187643908) (lf 160532187643908)) (node (lf 16107962574) (lf 95662612267052) (lf 16107962574) (lf 16107962574)) (node (lf 68727597867061) (lf 93462716678186) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403029131) (lf 878300893584719896) (lf 9003056050843736145988) (lf 10403029131)) (node (lf 30240126951443) (lf 1134990677302902808) (lf 30240126951443) (lf 30240126951443)) (node (lf 1549304248285069336) (lf 7379517383576880857140) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 16846315707) (lf 1044946171204460618) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 113260637044780) (lf 12013723795) (lf 12013723795)) (node (lf 12550824091) (lf 85767007567900) (lf 12550824091) (lf 12550824091)) (node (lf 942183) (lf 1008919572671742028) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 7305577262904345001996) (lf 3522833) (lf 3522833))) (node (node (lf 3959644179) (lf 113260637044812) (lf 3959644179) (lf 3959644179)) (node (lf 4899528713) (lf 123151745122344) (lf 4899528713) (lf 4899528713)) (node (lf 876587) (lf 1044909887320743944) (lf 876587) (lf 876587)) (node (lf 3162439) (lf 7231925398996240449556) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 9002893911361545863218) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1008905279020367888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 963870381587218476) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 1004411580500721714) (lf 16980549861) (lf 16980549861))) (node (node (lf 42334217707533) (lf 89620666974236) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929061901273685835922) (lf 6715425574329711493144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 1008905279020564532) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 5460866824533992112136) (lf 1056879) (lf 1056879))) (node (node (lf 10268876947) (lf 837765199141748782) (lf 10268876947) (lf 10268876947)) (node (lf 516155) (lf 1008892084880769052) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 8265123242996786741326) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 8560054939110678544396) (lf 3440927) (lf 3440927))) (node (node (lf 10477894764999764770828) (lf 1135020368882270286) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1044945627757707400) (lf 1008905279020367912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441600843852) (lf 1004411577950584844) (lf 1639378441600843852) (lf 1639378441600843852)) (node (lf 3457359) (lf 7748515297854340235284) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 95668450910254) (lf 891820483057057848) (lf 11208417415)) (node (lf 10994736874783114616842) (lf 1008919572671741968) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1098999269451923604) (lf 113254932774956) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130743) (lf 120952453587000) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 981874339434151964) (lf 3154255887) (lf 3154255887)) (node (lf 134152566751380) (lf 837753098675372056) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332555702301) (lf 9298276004821570879540) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067577) (lf 6272640657369000624136) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838659591) (lf 1008913530995081268) (lf 5838659591) (lf 5838659591)) (node (lf 1459205866317692932) (lf 8265042150715703230492) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257831) (lf 9298167939321234718810) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 7305793435686459179020) (lf 3326251) (lf 3326251))) (node (node (lf 990878240020267148) (lf 1117015865977405536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053962173196812426) (lf 1135009369000722472) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 1004400583371014164) (lf 16040911023) (lf 16040911023)) (node (lf 3440987) (lf 8560090982201348735014) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 8560090984400371990570) (lf 1204357)) (node (lf 6509830173) (lf 900805692213133328) (lf 6509830173) (lf 6509830173)) (node (lf 16040714443) (lf 1117010363385823272) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395719213236274) (lf 122606687027238) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 109961364447364) (lf 119857706909712) (lf 1099005860212703288) (lf 109961364447364)) (node (lf 11745452199) (lf 83565836828696) (lf 11745452199) (lf 11745452199)) (node (lf 8120967255) (lf 1135026961187029036) (lf 8120967255) (lf 8120967255)) (node (lf 16712106216) (lf 945864779774967878) (lf 16712106216) (lf 16712106216))) (node (node (lf 1204243) (lf 138551552344104) (lf 1204243) (lf 1204243)) (node (lf 31339638497305) (lf 8265105198911463276568) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 8043744296414825070664) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 990866690986672136) (lf 3260681) (lf 3260681))) (node (node (lf 3825475609) (lf 1135014320964337722) (lf 3825475609) (lf 3825475609)) (node (lf 127008023109831) (lf 9298140883638609985564) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 74773166489608) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440955) (lf 9003056020057410568204) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 882803388063350834) (lf 4630585349)) (node (lf 30239321546759) (lf 113254932512784) (lf 30239321546759) (lf 30239321546759)) (node (lf 63228026216531) (lf 819754091852234796) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675407238955417652) (lf 1004411579963850794) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 13624270987) (lf 89620398833688) (lf 8560235117180634153034) (lf 13624270987)) (node (lf 32439284424723) (lf 837753097467297816) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 8855256909476329340980) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 990907373118521426) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 123156241842220) (lf 14161436819) (lf 14161436819)) (node (lf 16845856923) (lf 1080949679992406044) (lf 16845856923) (lf 16845856923)) (node (lf 1925349) (lf 1008926169741606988) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 9002677717688710758412) (lf 3277077) (lf 3277077))) (node (node (lf 10537361547) (lf 123158389325900) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 810743593928343592) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 666609717040283660) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 8117369114535909539860) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 8560181060790966075442) (lf 4764803079)) (node (lf 31338833174537) (lf 102259682131984) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832787605) (lf 102259682132012) (lf 14832787605) (lf 14832787605)) (node (lf 2023543) (lf 1044957721042681906) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 783715955829489692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187605) (lf 7896017195049270280216) (lf 3557187605) (lf 3557187605)) (node (lf 8191345281055680184474) (lf 8265069185507607035956) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 7231754255613330292744) (lf 1007711) (lf 1007711))) (node (node (lf 99516071190661) (lf 963877534318641198) (lf 99516071190661) (lf 99516071190661)) (node (lf 565315) (lf 783712102170083356) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 9298167932724164952142) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 7305712370893166362636) (lf 3178789) (lf 3178789))) (node (node (lf 10478164980977407000588) (lf 1080981571400237142) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 58829979639883) (lf 900819985864507432) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1004418175020449804) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 9002902902068126203924) (lf 3195219) (lf 3195219)))) (node (node (node (lf 22541666230281) (lf 10939072528) (lf 1044942872669356088) (lf 22541666230281)) (node (lf 129204361715851) (lf 1008926169741606928) (lf 129204361715851) (lf 129204361715851)) (node (lf 7986667603) (lf 131948912148524) (lf 7986667603) (lf 7986667603)) (node (lf 16577781943) (lf 134148203995192) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 1080971123422527516) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855638) (lf 8043681219631762702360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839366271999406604316) (lf 900822185156345914) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658034785) (lf 765686707202113544) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282175639) (lf 107214598144054) (lf 12282175639) (lf 12282175639)) (node (lf 15369543813) (lf 927827290380402716) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 122604673818632) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 8560172032700990390284) (lf 3506479) (lf 3506479))) (node (node (lf 778273) (lf 1135039058432458864) (lf 778273) (lf 778273)) (node (lf 42336231399437) (lf 1008916274136809512) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 882786897200971796) (lf 7584211049) (lf 7584211049)) (node (lf 3178845) (lf 909818389160460326) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 909820588183715882) (lf 1204359)) (node (lf 1368227) (lf 2953117712) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 1135026961187029032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 909818390569893926) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 131954482479120) (lf 9002902928456405270596) (lf 2885787659)) (node (lf 16040452263) (lf 900803493189976088) (lf 16040452263) (lf 16040452263)) (node (lf 8120885273) (lf 1117024657037197356) (lf 8120885273) (lf 8120885273)) (node (lf 8255332443) (lf 1044943972181205062) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570207763) (lf 107214463729708) (lf 5570207763) (lf 5570207763)) (node (lf 11511308765289750364184) (lf 9150566928849641881624) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1827031) (lf 9298122893429356281928) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 8560199052099731406856) (lf 3244301) (lf 3244301))) (node (node (lf 84122707067016) (lf 963880284506996808) (lf 84122707067016) (lf 84122707067016)) (node (lf 8486430125394151096454) (lf 98959536521256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461640) (lf 891787499385962504) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3350935) (lf 9002758786880050085908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3539315) (lf 990889780730855474) (lf 172037)) (node (lf 10847144912193109426215) (lf 136347495268368) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12470512453668972421186) (lf 963869282075574316) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641320629) (lf 1004423674591936554) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7453250302387237781643) (lf 963877532842246168) (lf 8560280157574954451026) (lf 7453250302387237781643)) (node (lf 11289920815357093109778) (lf 963853888912719896) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 67626072694859) (lf 9150422829054728552500) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389566557) (lf 1098993765584724050) (lf 8389566557) (lf 8389566557))) (node (node (lf 29139004497941) (lf 131954482479148) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532061) (lf 810733698323677212) (lf 1532061) (lf 1532061)) (node (lf 1925351) (lf 1080987063388209228) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 7305658327697637818380) (lf 3375389) (lf 3375389))) (node (node (lf 12550627467) (lf 138549404860492) (lf 12550627467) (lf 12550627467)) (node (lf 110514274869385) (lf 1116988373152940072) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389533803) (lf 765688908842614796) (lf 8389533803) (lf 8389533803)) (node (lf 3244363) (lf 891794094777892884) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 8560199075189475590194) (lf 4765048839)) (node (lf 7046897705) (lf 1080973869248479248) (lf 7046897705) (lf 7046897705)) (node (lf 16443482309) (lf 109956263641132) (lf 16443482309) (lf 16443482309)) (node (lf 8121147447) (lf 107756703440952) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771370446980) (lf 819744752848519196) (lf 85771370446980) (lf 85771370446980)) (node (lf 7852204085) (lf 9297969744653746339864) (lf 7852204085) (lf 7852204085)) (node (lf 1810525) (lf 8855401024664405458996) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 6272559592575707807752) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12147990677) (lf 1116999921649516590) (lf 12147990677) (lf 12147990677)) (node (lf 1614019) (lf 8264952078723155656732) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 9298140915524447191126) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 9002812825677532119052) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230805) (lf 1008926174237950042) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233316286277107722) (lf 1008906378532012072) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 1044957718492545036) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 9002956945263654748180) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79790579942186610048679940) (lf 107214061027344) (lf 990900775847247928) (lf 79790579942186610048679940)) (node (lf 1053937981793255562) (lf 702645107438092312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7986667543) (lf 981897974504865836) (lf 7986667543) (lf 7986667543)) (node (lf 8121147497) (lf 909834883244310596) (lf 8121147497) (lf 8121147497))) (node (node (lf 11745222791) (lf 10939105320) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 9298059816646293913624) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 9150548933142830039098) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195139) (lf 801715504221143048) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 12282159239) (lf 12282159239)) (node (lf 56630687899719) (lf 1080949679992700956) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 122610311200831) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375413) (lf 8117459182130410602508) (lf 3375413) (lf 3375413))) (node (node (lf 188431) (lf 83565836697616) (lf 188431) (lf 188431)) (node (lf 6241755205) (lf 113254932774952) (lf 6241755205) (lf 6241755205)) (node (lf 1974511) (lf 909808494965243924) (lf 1974511) (lf 1974511)) (node (lf 3342685) (lf 1098969576328593446) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 8560199068592405823526) (lf 548869)) (node (lf 1269903) (lf 963853888912556048) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 136347495530536) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 1004423673115541524) (lf 7852679251) (lf 7852679251))) (node (node (lf 110511187370119) (lf 109964249595920) (lf 1044946171204288568) (lf 110511187370119)) (node (lf 3020251149) (lf 702645109854011416) (lf 3020251149) (lf 3020251149)) (node (lf 135804116066455) (lf 1008923970718318636) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121032761) (lf 1004423676336767044) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143082815497) (lf 113260637044776) (lf 18143082815497) (lf 18143082815497)) (node (lf 1107986125593821334) (lf 1080947480969445400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101304989) (lf 1008916274136842312) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 8117369107938839773192) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 963877535123947578) (lf 13745439023113) (lf 13745439023113)) (node (lf 98530627489893313900199942) (lf 9150512887853136592924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860044872) (lf 666607518017028104) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473719) (lf 8560199054298754662412) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3244397) (lf 7305793452179133595690) (lf 1597579)) (node (lf 3557105669) (lf 117653515862032) (lf 3557105669) (lf 3557105669)) (node (lf 131956429406408) (lf 1135039055815114792) (lf 131956429406408) (lf 131956429406408)) (node (lf 16309182643) (lf 1004423674323501094) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 107212584615960) (lf 8560235113882099269700) (lf 5033385995)) (node (lf 1966254) (lf 1008889885857480728) (lf 1966254) (lf 1966254)) (node (lf 1549304248956272712) (lf 9150512897748741242926) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 16980599003) (lf 1004418179181199434) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 10939367468) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 9298239960631389061144) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450695200) (lf 9298239987019668127816) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440913) (lf 6567707499954620760076) (lf 3440913) (lf 3440913))) (node (node (lf 1269787) (lf 1117002669690388552) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 113254932512808) (lf 57729259987013) (lf 57729259987013)) (node (lf 909419) (lf 1004418174752014344) (lf 909419) (lf 909419)) (node (lf 3260741) (lf 8560054943508725055508) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3342709) (lf 7748515314347014651954) (lf 13221568645)) (node (lf 1035927981531652258) (lf 927840484519739408) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16309215443) (lf 1135006070465789996) (lf 16309215443) (lf 16309215443)) (node (lf 16712114405) (lf 882803388063408178) (lf 16712114405) (lf 16712114405))) (node (node (lf 42332338626565) (lf 1116982327987077144) (lf 42332338626565) (lf 42332338626565)) (node (lf 8929061901273753084066) (lf 1134990677302935576) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439179) (lf 927840484519936052) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549853) (lf 1099000919389798492) (lf 16980549853) (lf 16980549853))) (node (node (lf 10182836931263069331460) (lf 810743601377476654) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 2072757) (lf 927827290380140572) (lf 2072757) (lf 2072757)) (node (lf 1925315) (lf 8043744299713359953998) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 7305676342096147333132) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 1080977173353726030) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495625) (lf 927840484519739432) (lf 13490495625) (lf 13490495625)) (node (lf 8389533741) (lf 882782499154460684) (lf 8389533741) (lf 8389533741)) (node (lf 3457357) (lf 1098959680723943444) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 8560280139982768406578) (lf 13355786375)) (node (lf 32438613270539) (lf 131948912148496) (lf 32438613270539) (lf 32438613270539)) (node (lf 120960373522580) (lf 1080973869248479276) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130803) (lf 111057050353720) (lf 16712130803) (lf 16712130803))) (node (node (lf 10470137988) (lf 107212853313564) (lf 10470137988) (lf 10470137988)) (node (lf 16443154611) (lf 8855256894083166552088) (lf 16443154611) (lf 16443154611)) (node (lf 51133398229021) (lf 9298167918430513791028) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023647) (lf 7453151213295266594824) (lf 2023647) (lf 2023647))) (node (node (lf 3691192343) (lf 963877534721294388) (lf 3691192343) (lf 3691192343)) (node (lf 1459208065542299714) (lf 900805692481929244) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16040927463) (lf 9298276023513268551766) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 990868890009927692) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 1135026965952036954) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173398212802) (lf 963872580610506792) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 1004396185324437524) (lf 16040943823) (lf 16040943823)) (node (lf 3342681) (lf 8560054953404329705510) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162467) (lf 801734195918815274) (lf 9518817189505810874372)) (node (lf 122056126677134) (lf 85764591550480) (lf 122056126677134) (lf 122056126677134)) (node (lf 12322920488879339945998) (lf 981902372551442472) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332435) (lf 1099000914557960212) (lf 8255332435) (lf 8255332435))) (node (node (lf 109960357789828) (lf 113262784528400) (lf 1098993765584617528) (lf 109960357789828)) (node (lf 61026049810471) (lf 8855139800492854706200) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553853078) (lf 1008926169741606956) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437736) (lf 1099000917779185732) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1224996691971784716) (lf 131952334995496) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772715033) (lf 8265069170114444247064) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826911) (lf 7896134315027861192776) (lf 1826911) (lf 1826911)) (node (lf 3457287) (lf 891787497708126216) (lf 3457287) (lf 3457287))) (node (node (lf 1677893641) (lf 1080971125435793466) (lf 1677893641) (lf 1677893641)) (node (lf 118211393167559) (lf 9298122869240100470812) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 765686709819359240) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326265) (lf 9002956940865608237068) (lf 3326265) (lf 3326265)))) (node (node (node (lf 872488965) (lf 3375473) (lf 8560199070791429079082) (lf 872488965)) (node (lf 160532187676676) (lf 98959536521232) (lf 160532187676676) (lf 160532187676676)) (node (lf 131956429406408) (lf 927837185984806956) (lf 131956429406408) (lf 131956429406408)) (node (lf 1675407239156768882) (lf 122606955462698) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 11476770955) (lf 878301993096364056) (lf 8560199086184591867974) (lf 11476770955)) (node (lf 63225610018867) (lf 783709901133545496) (lf 63225610018867) (lf 63225610018867)) (node (lf 12691900407449786056728) (lf 819754093328646196) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 16846250203) (lf 1044957722653294666) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 117658683621420) (lf 14161207443) (lf 14161207443)) (node (lf 16845856947) (lf 963856087935942684) (lf 16845856947) (lf 16845856947)) (node (lf 942187) (lf 981902372551442508) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 7453151215494289850380) (lf 3178773) (lf 3178773))) (node (node (lf 3959644171) (lf 113262784528460) (lf 3959644171) (lf 3959644171)) (node (lf 57729259986953) (lf 131948911886376) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 1044957718224109576) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 7305712375291212873748) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7453376416366379712562) (lf 1105927)) (node (lf 3825541159) (lf 1080962874132037648) (lf 3825541159) (lf 3825541159)) (node (lf 8929206034056095482002) (lf 1008906378532012076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 1004413779524010034) (lf 16980549813) (lf 16980549813))) (node (node (lf 42334217805837) (lf 107212853018652) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 7379508360984463310872) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 1080962874132234292) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 6124949611188743929864) (lf 1056863) (lf 1056863))) (node (node (lf 10537312403) (lf 95668450983982) (lf 10537312403) (lf 10537312403)) (node (lf 516151) (lf 1080949679992438812) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 8855419053356566134862) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 9002776796880513089548) (lf 3473695) (lf 3473695))) (node (node (lf 85837127537679366701088780) (lf 981902379597906006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 1080962874132037672) (lf 1663051) (lf 1663051)) (node (lf 1639371844128178220) (lf 909804096918732812) (lf 1639371844128178220) (lf 1639371844128178220)) (node (lf 3490127) (lf 8560172037099036901396) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 107212584452112) (lf 909834881834975288) (lf 13355901063)) (node (lf 10994736881380184383498) (lf 981902372551442448) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 134155184144532) (lf 117653516156972) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577880279) (lf 122610311200824) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 981891931620196380) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 8855274908481676066840) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 1116992771199696950) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 747672308692598792) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838921751) (lf 1135014320561684532) (lf 5838921751) (lf 5838921751)) (node (lf 1459208065340948484) (lf 8855337961075482624028) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040911047) (lf 9298276025712291807322) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 7453367388276404027404) (lf 3359023) (lf 3359023))) (node (node (lf 270363) (lf 1135030262339436640) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 109956263641128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 81368088772628) (lf 16040714415) (lf 16040714415)) (node (lf 3473755) (lf 9002812839971183280166) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 9002812842170206535722) (lf 1335429)) (node (lf 2214797329) (lf 85767007469584) (lf 2214797329) (lf 2214797329)) (node (lf 13893197967) (lf 1135024762163740712) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 882796792805621798) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 119859854393360) (lf 7453376426261984362564) (lf 1138699)) (node (lf 11745452175) (lf 783709901133512728) (lf 11745452175) (lf 11745452175)) (node (lf 6510272537) (lf 1080987063388209196) (lf 6510272537) (lf 6510272537)) (node (lf 2056315) (lf 1004418178912763974) (lf 2056315) (lf 2056315))) (node (node (lf 1543675923) (lf 95668450738220) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 9150548914451132366872) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 8265105225299742343240) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 1044909887320424456) (lf 3293449) (lf 3293449))) (node (node (lf 3825410057) (lf 109962102145096) (lf 3825410057) (lf 3825410057)) (node (lf 127008023044231) (lf 9150593952646429409308) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803273) (lf 122604673761288) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473723) (lf 6567788569145960087572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 891810587452309554) (lf 1409392645)) (node (lf 56628540153895) (lf 117653515894800) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033618214931) (lf 900818886352863276) (lf 50033618214931) (lf 50033618214931)) (node (lf 1675407239156768820) (lf 945849386612178986) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 11476885643) (lf 107212584878104) (lf 9002956974950468698186) (lf 11476885643)) (node (lf 63225878470707) (lf 900803493190008856) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626206978123) (lf 9297978767246163886132) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 1004423677276291154) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 123151745310764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 1116978477548240924) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 1080983764853276748) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 6272640659568023879692) (lf 3293461) (lf 3293461))) (node (node (lf 14698127515) (lf 131952334995532) (lf 14698127515) (lf 14698127515)) (node (lf 7047028745) (lf 900815587817930792) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 1004384090159480844) (lf 16846250155) (lf 16846250155)) (node (lf 3342663) (lf 8560090972305744085012) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 9002902918560800620594) (lf 2617368583)) (node (lf 57728185999399) (lf 109956263641104) (lf 57728185999399) (lf 57728185999399)) (node (lf 16443400389) (lf 1008908577555300396) (lf 16443400389) (lf 16443400389)) (node (lf 8121147507) (lf 1098976173398417458) (lf 8121147507) (lf 8121147507))) (node (node (lf 81000834017453136398098442) (lf 878297595318222876) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7852171315) (lf 8043591147639215128600) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956933029675162) (lf 9150512901047276126260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007679) (lf 7305541231908302716936) (lf 1007679) (lf 1007679))) (node (node (lf 10268876933) (lf 1008901984982138926) (lf 10268876933) (lf 10268876933)) (node (lf 581699) (lf 810733699934355484) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 8265123247394833252438) (lf 134155989721284) (lf 134155989721284)) (node (lf 3195173) (lf 7748434228663000907788) (lf 3195173) (lf 3195173))) (node (node (lf 10478164982626875768844) (lf 1117010366271782998) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 99740291233317385855918146) (lf 100060658843688) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211023) (lf 990868890211549196) (lf 7584211023) (lf 7584211023)) (node (lf 3227987) (lf 7748542319452104507412) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 10939105296) (lf 1098986069003108408) (lf 40133852274697)) (node (lf 129205167022219) (lf 1080983764853276688) (lf 129205167022219) (lf 129205167022219)) (node (lf 5839151127) (lf 136347495530540) (lf 5839151127) (lf 5839151127)) (node (lf 16577650871) (lf 134155384815672) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 1116999920441557020) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 8265042148516679974936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861148) (lf 981886979388571706) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657969249) (lf 7305676339897124077576) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429659287) (lf 963877534855512118) (lf 14429659287) (lf 14429659287)) (node (lf 1026930679425286276) (lf 963856087936237596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 122605479125012) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 9002893890470824935436) (lf 3522863) (lf 3522863))) (node (node (lf 221207) (lf 1135039060579942512) (lf 221207) (lf 221207)) (node (lf 6241755211) (lf 1080973869248479272) (lf 6241755211) (lf 6241755211)) (node (lf 8657969257) (lf 1004410478975811604) (lf 8657969257) (lf 8657969257)) (node (lf 3244381) (lf 945847186716295206) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 945849385739550762) (lf 1335431)) (node (lf 1400995) (lf 98959536488464) (lf 1400995) (lf 1400995)) (node (lf 15101190345) (lf 1080987063388209192) (lf 15101190345) (lf 15101190345)) (node (lf 16577880275) (lf 1004413778718703654) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 138549404860432) (lf 7748542345840383574084) (lf 5033271307)) (node (lf 96218744414351) (lf 83567984312344) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120967241) (lf 1135039055815114796) (lf 8120967241) (lf 8120967241)) (node (lf 8255332411) (lf 1044957722384859206) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570224147) (lf 100066497314860) (lf 5570224147) (lf 5570224147)) (node (lf 11511308765289616048152) (lf 9298140881439586730008) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1827023) (lf 8265123239698251857992) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 9002920909869565952008) (lf 3293453) (lf 3293453))) (node (node (lf 84122707067016) (lf 981894683016511560) (lf 84122707067016) (lf 84122707067016)) (node (lf 8486466154191170060422) (lf 100059182366760) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425608) (lf 1004411577682149384) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 6567806583544469602324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 1044932977064607794) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 95662612267024) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12470404365078690807826) (lf 981883680853491756) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549875) (lf 1044957720505810986) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155085) (lf 981891931351760920) (lf 9003056064037875679324) (lf 1155085)) (node (lf 102816619602099) (lf 981868287690637336) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033349713947) (lf 7896107282434980642868) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619420) (lf 1099000918718709842) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182728842672787832836) (lf 136350381572140) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2072763) (lf 819740897712635932) (lf 2072763) (lf 2072763)) (node (lf 1990887) (lf 1117015860944044108) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 8560036924712169029644) (lf 3391773) (lf 3391773))) (node (node (lf 14698111115) (lf 138551552344140) (lf 14698111115) (lf 14698111115)) (node (lf 15638012103) (lf 819754091852234792) (lf 15638012103) (lf 15638012103)) (node (lf 7584178253) (lf 801717705861644300) (lf 7584178253) (lf 7584178253)) (node (lf 3260747) (lf 909808493555810324) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79187223900077411688054791) (lf 3359103) (lf 9002920932959310135346) (lf 79187223900077411688054791)) (node (lf 7046766601) (lf 113254932774928) (lf 7046766601) (lf 7046766601)) (node (lf 14832672917) (lf 927851479636181036) (lf 14832672917) (lf 14832672917)) (node (lf 7986896951) (lf 107758515421240) (lf 7986896951) (lf 7986896951))) (node (node (lf 85771370446980) (lf 878301993364799516) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864341) (lf 7379517368183718068248) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555817037) (lf 9298122882434240004148) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056439) (lf 6567707497755597504520) (lf 2056439) (lf 2056439))) (node (node (lf 6641530511650192507012) (lf 1135002774548742190) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1630403) (lf 8855247889082935050268) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8855446079352376918102) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 882782497342423052) (lf 3326245) (lf 3326245))) (node (node (lf 10537361549) (lf 1008926176385433690) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233317385788735498) (lf 1080963973643681832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 1098955282677751820) (lf 16175194347) (lf 16175194347)) (node (lf 3178841) (lf 8560280123490093989908) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760533807327459983364) (lf 98966985670672) (lf 1044943972181000248) (lf 79791760533807327459983364)) (node (lf 1053944578863022218) (lf 702645107706527768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834326425623) (lf 1008919572671741996) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131113) (lf 1004413780731969604) (lf 8121131113) (lf 8121131113))) (node (node (lf 13892706439) (lf 95668450738216) (lf 13892706439) (lf 13892706439)) (node (lf 100617260679318) (lf 927825091357147160) (lf 100617260679318) (lf 100617260679318)) (node (lf 16980353243) (lf 9298167921729048674362) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 7231925392399170682888) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 1116999922186387510) (lf 14429642887) (lf 14429642887)) (node (lf 56630687948871) (lf 1116978477548535836) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 127558314950719) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 8560181039900245147660) (lf 3424565) (lf 3424565))) (node (node (lf 778263) (lf 810731499300257808) (lf 778263) (lf 778263)) (node (lf 51132458639373) (lf 117653516156968) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974505) (lf 1004413777510744084) (lf 1974505) (lf 1974505)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb22227c363089d091610e8244873f0d7c1cf44918a3a1242247c51d091d123628e848c859b088416642c784420b1a165c22105950a0610f828087430d7c1d0439d86be0e721ccc35f07310e6e1af839a87d70d841f543ed86c20fb2244c51d0911122e28e848a89b7146c26d44d78a36135a26ac51b09a9136628d84d8a1930d84864520386be480a8e9c21f23a5446628e9118a2c308848b0522780964372912c04523b2057a911d0cf049615b41e6474b8e96080a910c03f06d9487e8d3836ca43b04748f4521b8aa2166c90cc53f0ca51e164278784a42f01a41075211a42218ca90ac63324270db4908c7a91089483e08d91e8a41b0a5c059827ca4171cdc422520980d203f412452078aea15b43475205837e4412150c6eb0542083a901c0710aee0e8207ec0fd01f200aa1b6c35506d948062a08021049147fe33691fd82ea0c0a294c5050a5147ee0d481d0a3f3085440681d10e8f1e7c3a351f78bc2177c2a751f582ea0bfa426c84f109947ce2b6859aa3e301948f7c045011547b614a827a9f130fcc2008f88a3d71b7c36451e986aa00fc0a191a706d9479e1b1835d08d5479628e90cf23ae19cc24751e386c216e42a751e1809202528efc5190a5147762d6809d0a6209b440b876d8f3a1db28edd17323ad476600e808aa3af019412551738aea15c4375482f8aba01542c6808310421c5e3ff87168edf03b41a785d90dee45cc2fc882f0edd47560768292a3a716e405d827ea3a31bb431686bea39f17b42f4854ea39b11cc25651c9813a09ba8e2ca5716ce032462e51c3a38647148e484a51a0629640668c60a38b127424d8b7118d2033c68551c3a386471424c8af11406033455b5131850e44c28e5c4a51a2d47265c68c8b019229ca8e3c49d092e126c69251c59512281c0648abca3872a4450680c9158946fe0cb818f1e5146f68de91bf07e63dca8e0c3b506d946fe1fb91bd9f0a0ff47b751bb9dea063c7d051b98dbe1a4a8dbc6ef0d7d46d60bb848ca36708140cf51b1815209ba898c4010b5a0d5404e803b22611ea63ff87a8a35f08140d151ad823a00f4170911b235744340a147378ffe1cda2fdc5fb0dd546a61108173025a092c29f82c88fb31f643e9882d10a21d6c41f822d063618ca8d3c7ab0e731e7439c51a58a7a14fc35a51a38a6a14dc35a50cf8aee433a8d0c5d906a203b4148519f8a221bdc293519d8b5a02748a3826d233743ac3aa519986be147c28e83a0a32f063c0a15195854602d408083eaa32702a4136477990a21de28c8d1910b8e17246a0519198e6171464d518f84b609447f8518d826a113a17ac34f05e9462e38987a286d700d41b5518986be01ac08083a0a30f02c41f45185836e06d41f4518390c21dba0e7c5110a4e073c8c0c8030d4b216439f46a382ee068a073c6a50d46153a071c0e30026039a124c21d049145fe05883eaa19f0874867517d8b6a0fac1f380250d56153a8bdc5510c86166a8bcc1f9021d45de0d584c4a2eb17642fc51738bb208cc149517181620fb28b7c6ab0896135a404c80b101145b60ba81a2a2d71a840d88326a2d31ac42ef86eaa2cf14642838528a2cb146c35986eaa2c701341bb51618c4e04d4164515f85b2046c0a2515d8aca01741c5515b84a208ac04091598eae1c4e4298712a2af0f2c04747618086037a1b7c35500820dba37dc6fb0ec208fa8aad1290b15454e14582a6a2a3209c3ac514f84be08aa8a6c6bd080617428a5c7ad0f410d9e1aa8366a2931af431a514780720a2411751458b56173a8a1c04301c145060e28144a27f16b414385cea27b03740ec820ea2770dac89cc5d1226f1e94413c849104d44a614585f3054d1d9e8948766a26b0124899c1e501b944c613787670df61e841b7512f8cee06041815121815a4482896c35506dd44ae01d836e8f731ee4894c8510f41449e2e784070be610aa892c1cb01b1448e3dc88510ea9448600d80130156023488fc19b041d447608e8144a2370b8411751198cee0604246511786b6181c08e8442a22b03bc2e885cf0dde444e35f91118222215c42c8724a21f0514886c75b0e6b20b439a510b84061fac42c874a8e371ee4428871aa2131a2c375510780960dda882c6a709ad025605780dc812702540088092a2030d8488051038b560fdc2e851018b7202ec1f550ff815e0a5413e412782be04960938125041d43f62438678a1db43b43b050fb86ba0ee420983770a6a0faa87cc51f0bde1072866c22105d24332871c8190b19001e003800321c51d9630482ba8e171c2c3b250f78ec61ed63ff87b4a1eb0a5415350f38dba17e442f882f90c220ba878c8510f711eb637d87aca1df1eb4876c85110311f1e41a87c6a1d721443b350e98b5a09b2873c177041d1e3e385878ea1cb206441f90e48e071c0c3ec481b8aba0e2237fc6ff103543962c6852d0c5d43762a990dc8f5f1bfc3d750e38b560f6a870c7bd10921f5a383c7070ed5437e2e887b910a2209286ec35d078a0dda3e0c5ff0b391c1e38387c0a1b721443b050d98226435e4038729906a1ca286ac17b02fe00aa869c17d02f200aa868c17302e200aa867c07104950a7e10e829f04f14336094861d0591432e5848d3f092e34ca864c1b5036e0fb2863c3fb080241ba862c6810c5d430e343819716110da61aa8368a18300cc01e80391d99) (ReplayFast.packedGroup 6 0x4b5e0298240a5ab16dc13f52d3827a08440e852d1842a49aa967d2a903a14b3627784eb16fd4b2e022808ca5931f3440352c785fe19c416552c5855645aa904c2ab064d46de90491b6a58704a416252c18302123a95fc177091d4af690486be994f03bc0768ca6a577482429352b986c60d8426a52b78cca0bd295ac8010a4d4ace04692b1803a057a957c7490fa14ab691e8110a557044491781d0a5531d143cc473f89de1cfa953c17723254a9637f880ea5471cdc3b552a1888a446294fc1ad064d4a7639087aaa5371bfc3d15299808a47540155297a3aa022a94ac573073d4a4e3ce81ab0d32080c23b84c2a52305d40d0528f8fd6200a946c0ef021d4a2e927836c836706cc0da802aa513083c17c82a2a50f1ca43a652858fd61f2a941c58300f248da940c153034149fe33786eaa4fb0f4493dc5dd081d49e631086eaa4ef177414852758b1a49ce37f8756a4e300ec06c526f888a135c36f848ca4db03b4087526b89de49a63788526a2eb201c41987291002460c07685d922ea216412c8110a1cf06a434d832882a31474873414982a20524015526784ca0ca2932c1530349493e3af87aaa49b460c3914ced8d420f442624ce9a1a60c12672c0f70821334641c810e997b13bc6224ca58d66136a622c215019248a49278843900e07e4394810e8cc71a6c0d4834d09de1bc410a85111002200c3c886a510860ca419381d103a61afc04e85ad0c12046c06585cf104a43ac3bc875304da0aec33185db10252f462eb924c96c3012406f485d8e8e2172528cced069233446768bd119ca33a45b0821509da0cfc1528c45197a294465280cf035203b4931c1d324c348bc087525d82ea0c12661c06504912f46676834916c20cfc65e81a9188a33a45e8842519a2294466180cf042601e408987250d4a491c0e94ceda4ba33b292fc56d0491497666885cb188904269178108a4b7175c2075259a2a21742927c215249d495e0a981eca4ab070435984d899d333a466885c91889494e27e91dea4a3085429345098a12477a927d2292302074a926c0ef081d492e0d481d281cb02c4072524983a64604293524789ba477a39dc6a50e7549168ea808ea487141c0f652418bae17e291fc809106d48f63e48722a477177414952398ada475a91bc111246b20e42fc523383a648c6089922f8e521d0a916c7030f4d48ae34c84c2a447082c0d152099086200a8f6d22923cb435c08851db8eda1d4286cc21b019a436429351d580c2018c10751c18e0a1d3a8bcd17903a546a686c9228a33b080c40b48398e5a20e28cbc04301ba465600d808aa3270e3c247517d8d32213a8bbc0ef0221457e3cd880ca2b704d431382caa27b012489e513b86aa44ea895c21d244520be1d7882ea23708748ed47d985ba1f620e7c215039d43fe1b0919490d700cc8ad4869843a4822433c21d23c9219601891968a5314642944863880244aa430c0352381217e10e91ec90b30d448ea485782ea46a2429c28923390dae1aa836a90a316bc8c9484f8a2645da40dc3571035212601e911a906b0d848be480b807e457a3ffc04322ad1fc610f90fe85230d4414843df86b20f7a293c5110a4d0e161ab838487170d5c1c542f7869e0bda149c35105250f6e1ac83da85e70d3c1794325869a0c923cfc03f06d111061ad8440870f0d5c1c3438986ae0e221c6c357071910f61ad843c887f0d6c21f44c18a261302262c5130989103e28b840e8e931e7c3a4479b8f3e1e6a3c5c79f0f151dde3cf87768e5b1e7c39642039016080a3a2c80b0e891f3e40587ce8f3b202c3f8472b90161caa007c79d001d1d7e3ce875e8e431e7439047198f3a1c623bdc79d0ef51c163ff87048ff71ffc3fd47e58ffe1f9238fc7ff0e3d1f6e3ff87da8e1320d43844833906a20ca3e6c8350f991dce41a87729023213c408477f909e1dfa421c85910ad1fae42c87ea8f2721643c9481390c2204a386c8610e191fa643087e88f9321843e4479190c21e423c0c8610f0120b641688428ff320b43fc47e3905a1f8a3fbc8490fed1ef642487bc8e3b212438e47e190a61f823c6c8530f191d4e42887528df3214437c47d390a21f4a36ec8670db920f643586dc9077218c36e481790d21b7240ac8650db9204e42f86dc8c2b20f430a481190761852298c8130a61203e40885308ea7203c2984751902e14c23a7c8150a61080e3a882028e9b1d3c10147498ea6080a387c74d04051c363a4820280bf1c3402f47098e1e017a007c709001d1c16382800e8e031c0400746fd8dfa003a37cc6f9001d1cfe10a85110a4e200c42c873f0352074442b869b0d7e2004430879105b20c9a191c34d06450c9e1a6832686530d3419444c38a26130a206c5170819104628b841087b30d641ec43dd86b20f721ebc35907ad110e1ad8442a41b087c90652058a364812882c51b2209475e10e91d6a36b14748da51e3843e478a914c21b233d46c62d791b0a30b0d848c2518786c2461a8c6c627231945c61b09170a2d70d348b5517f86c245fa8aec35722b9458e1ae9162a20f0d74883516f8a3645ba20ec51f083909e610f827884fb087c13e427b843e09ea1bbc35d06ed134e28d84d287df0d841f743e986c20fa21f3c36107cd092e10e824a848f0874123424d843a093213fc21f04fd0a7e059829e858b088416242c98442)) (q (ReplayFast.packedGroup 6 0x176c29e860706e6011c008835b21e21f4c221844108e20e7c07980c30df20e0c78d8289109250ec3ac40c3813e3c0c77c8f1b05c2443c195837d018633d2079c51321e20d348b586a103621e643ce80f30df2027c26282e10396443a079c16d07063c6c170910f27fe072407a820280bf00b42d2860706b60a1c079805f0ea503ce14387551091017e04e90eb239209b41ad87d30df2110c220816d01e608ec1c1916b0f26017a2edcef70552013402394250b721694303835b0cc2451c08e81210eaa1d6c6c38d851dba43ac3a9882d0512214c8e486350c66176c34d86ed0cb220eca1ec793064d3bde023804d0cc2048c08e8ede8cc30044016804d008e0dcca1286070b72451c3ad882d0c6618d437685a506b61d543a987d30a7a110c220851308e21a641cf866108e63bda330c661013a214c37c83510bb605b4079823b07061c2436e543785ae0b8476f542585c23c7e16e8ee09df7011c0268eeb1df61d54a124efb808e0134775811d287a3c7c00a801321d61f4ca1f82cf05aa3c2c77d83ed0966110c30094369df715142dc82cb1df60c84a06543f808e00b40268eeb023a46ac0c88f18a87b011c0268eeb06e60a24a1e9425a84a451aa1ec7550eb243c4a1dc827224d50de1658321065650daa1cc56b073950dea068efaa86b0cac8e9510fa21e451aa19c7d30e5d50c61cf8ee4a85f1104a16c00b071550ae9c3843ca8530cac13f54278d4e134aa12c2db1e31508e31794218b8a161aa0fc67f0b0d507613e941b8a7a0922a0cc5b907d9505e939822aa24f16ac1fd912727fd505604f83fb01a9504e1ad812101361be2a08c32b05954ffe04f85ab27fd503e2ae83af00aa0e22a06c5ad28170a1c8e454098abe4b5aa03c55d075e1632a02d4010709500e40d9401a70e10fa9ffc3fb07b54ff63ee93fb8e72050a8d5d1ab228d4fe61d293f788020da2248c67709214fd629a853308260e749f9c01b07d54fc6020822ea1bf027c2d583fb21be0f6a9f7c03900663b529f6d22d22592e5e2528b96846f182411682bb0ef21d5211ac235046e47029f5c1230c26110a9f4c18f01054f9e15e877b0ea102860508057001d4f961df8598a7c7005401180e0a7c316b42e753df808602349eec01b01c14f6e0e280e2a6e7010c9b953d9a25a44dc2e753d786da48b422053d58a2a11029e9c1c501b94f462ff8598a79f1a0431953cd802a007404653cb802a4f2601180dea78f0a2411553c58b5a45329e1c4b507b945468a885cea78303642749102a77f15742c553bd823a050a9ddc22d249e0da29dcc7ad0f420db29dbc5af23b646c29dac0c30df14ece13080350f561e8c38c86ff01060c4c2c653b18ece0da29d7d0eb04dd4dde13d937704f11c3e3c2870ea75b015404153ab807a063412d9318a753151432953a7a4e616229d2c5c10ea54e8e02093a1a51608b29cfc09d01a94e76203881aa7374a2c11552a5a54a16329ccd2730b154e5e2d68752a72b4e44698813316014e4e2d783daa72311c48658495093a2c129c7c53d07d54e362518d56a6fb0b649be538b871614b42205389871611049c3c7030f6549d693a822ca70b2c7426f8b22a707125c6b55381a2b208aa9bfc51701ee080a9bec60926b94dee01e82db031a44329bcc5970d194dde29e801b04994dd62a983c522c54dce046801b01bd4dc60cb8082a6df17fc213536d813e1d7438f80d8a6d7104c88053698aba0e129b3c067073d4d9605485af07b94d8e04f80d8a6c315549afc047078e0dda9aec67f0c654d6e09a862705994d660238376a6af1ddc41e520ba416050a9aac143241618ca9a9c09d01b11c7638e8758a6a30ecc1b6534f815e09e29a6c3af0aba01541c5534b807a44360a1910d04594d261d3855d0b194d1e020836ca68b15ac1cf53438c26048c22053418322050a99fd33b04594cf6117933b8c664ce6416875aa66f011c86e533588c2477a999c15903414cc60328244a65f0d3434d8812a65b01041b3932ba49e08aa93cc62524f14ca6065821303a54c9e2aa9106a64b18fc32691cea64703dc93d53218e0614c298fc177033d4af6404879d0a4e07bc262526b89c21a643788215257a49aa98ec3b10b194c6e019825b05ba4c66041915904594c5e0e086b309ad4c563218690a62706a434d8326a6231bc42708526a51b086c946530f8cca05bc17b530d84ca439a985c4ef03a54c263c28794a60f1e4c41d53058ebe1d42981caad2603171c5544d3d9a7a4bfe8c88c968b4708542d152fd8626059c32e82f69a7b46446b885cb1a794bee22984daa5f3472c5918af709322c528e5d1c72396358297acc9918ca129456052f1a5e24bd2548c4a1093e2a4264ad2f9192a138c5a952f989c213bc5a552418b024902978c4a125e14bde2498aa2892306042484a9389c22a4a97ad2f31a36128c57952f3892a125c57d52f1893e124c58b50a1a37a0fec20090a08267128c865412f826604bc10752ef8b9217146504b9589d613b426f8b94a5db2b1c2e28ac2a5d7111424452e98796168295bc16f256d4b9e0d887910651168e0d486a109c60ca495481d28b43168429985a2a2f3084c395874522f14b8e06592e2a5cb03bc971c21325c349ac96fd0d7021d4b760a6815700554a1e943810ea5b7086c28881110e46062438652d9888a1232918d2310399) (q (ReplayFast.packedGroup 6 0x3abc1f9803f023a44b43d5873902860b6c739464fa8a23abc0038e8b07e6147428d8363231a39543278e0b007e046ca38912c8c9f147428d8363231a39545c78ec3000e3a2ca288eaf07e6193c0a6845b089e3b2c30086bd288e0d9c3d3882d05ae18d25c7d4511d5e2e3c04f8ddd012e193c66b8e0b02a6055c06f4cd7971e003400194690f561ce409f81c50272514475780a91c7e027c6ee864f041a067c0218094971f193c1068cd71c1651b475d8b8f033d51b60038e8b007e51a43d587390a3a146c1b1918d08a63954a368eca971f2e3c28e851f08e63a7ca3ac3c11dc9335ea288eaf0b56001c74583f328d21e8487883dd06b2193c5c786e702b211542308ebb0d1a3b2c21b843508e6335c74f80350ea636bc2ac947380ce4662a34c0071d16514475783f31adf511c1b34007800e3aeca348ecb28a23abc5c786e30a321b9c28d868d28e6117c76186c9096a1af46b784951ad951ce0038ebb0c9e2e3c106819f08e6519c74f437f8b560fdc25a83d6800f51a4765835d28a23abc2d583590c9e2e3c106851d0a36463422c8e551c16182408d82d908a23b0c0cf83f72292519c41f88451d3e43c43a9873706fe001c0a154678a3a147ca3354718f561ce416a8142a88f511c1d28e9ea8df33345ab84e3199551b608d82d9028551ae18290cca8d3193c5c7820d0a3a147c22b84631d76067c2398e9f28cf019c1de839aa8cb0fd48964cd78a3e2e3c2398e9f0fa6181ca288eaf06b2110c37c804f233215643a98e7307aa1a0c16e8cd6a8c710cc2325461a25a493c9f85451a8a2517ea2e8ebaa78b0a1c9e2545d8a3a146c28f83e907ce008c2a2844ea7f74fec3d554518a36147ca2891871bb9516e190834aa8b3146428d850ca8a3514ca288e3ea8a7146c28f80bb0b720fbaa28d4531c162e3c28c851f28b25144745545986b6218c89887ab06421d7c8a382cf1ce60b741688ecb1caa04a4a2bc61d0595514e09c864f171e08340cf84731d3e0f04a21544f8d6e1432a23c51d0a3e0e8c1d9839b00ce36ba327d44f0d6e193c5c785190a3614340e29453160a511c249845d08c2114c7458e0b1d7600fc3cf811d284951562498ad8963f146428d8b0f07a22c7a587c5190a3e2c3aa29c64f289e172ca268e8b08be11742288e0b1d9646b475d544f8c9e2e3c28c851f289e513474584511d7651462398e9f077210a2a27c64f16162e3c3639446a89b472c1f98eaea8971b34293544981e203d437c4b0f961e125458854478a321b9c3469390a88b147428d8ef6a887147428d851f07320e6c29e801b07dd4cae011801d0252466472a853d27d60fbc25a8eaea5030104995912c964b0ffc8964b1f9636125458e4a93951a2c7c545464f95260d1c3274b1f89be2a1a327c64f1d9639cc761851905ba510a549cec30a322a4c58f8b2509ca2c1258fc4e109be2c2a549cec30a32146c58d8b1f09d62c0a327cec30a32146c9409445288e193c5499449163613bc58f544989c613a45925447a5020d14a22cec30a32510e28d8ad915ae137c56852819ce62e3c106851d0dce147c16d82d11c163954866845b060a480c75d84731d3d2e3e28c851d0a362e3c5898b1525023b0c27184e115120d2458c5281a5023a2c28f851d171e2c3428d8b1316020f44a1dd1cb1d5d4a065c78e730a3a1b9c22e8ecb0d1e1a0c58b4b8f841a4a045c794311d16146428d850d0d6e50ec75785190a3e16ac1f994410b9a20ac3d4842907460d9aa20c5190a3e50fe2f9842ca877146c28f918707ce44041f48ddd0b4a14f471f801b23320a1c74f8357239644e44315431841a117c0d0527781ee49da5c7c20d171e0682a14c5190a3e10a25c7cec31ce6147428d815302b250c45c7942905ba3b2c321943b09c6356c18b8c0ea8772e3418b8b2ea853147428d8cd909c62d625c7d4290a3a146c5c7543182b239cc28c851d19b6146428e86e70d26358418b8c10971f35742718b8ea853147428d84e109de2e22a12d1a7027d502e25493c38fc21e8a91fc1e701c5472e28d851f230e10046ee51c98dee48a491f85f8810b4e040424f1f8932127c6084f1b8cf6146428e84a323953bee095844e9df3127466d4ef786c64632774c2e104593b9e6e692031b753b96033839a9dbb16ac9ec4d858c221a6c15e4a9395162a4c5464cf586ce4a6c2c545db876208ee34382570b19017e77d85db00be0b8411d4661864209fa32cc7370fb6050c24e844086fb017411f405f8bb63bec3038373008e0134016801100be50dc144822f0eaa1d6c3e9882d088218cc23884730cfe3b949a28ee880bf3bec02f8607008e0134016801306fa3b8416e822f0eb620b434186328bb70134023805f023a3bec78f8607005a004c0268047023a048c76f837d045e1d6c41686330d063b821bec28328523b7202fcefb0c0e0dcc1ba8047009a00542d2853d0a8a017c091811d1dbe19643aa875b21d620b41be86330cf619fc2cf8ee886fb0b3c16583210656502c76e405f9df6176c3038373008e0134016801100be3b9c04f837d0eaa196678f914686fb14f42d2835b0fa61d4c37c844108e20e0ca18405f9df6017c16c823b8c0e00b48a391ab0eaa1d6c3e9882d08821274319416d852a0922079c09f07f24f0a02fc5a50c0e0d6c079805f0ea503ce3aa80c38512212202fc05f005a) (ReplayFast.packedGroup 6 0x463477d853f0606475a25bc5190a3a143c28d851f096d0ab60038e8f0cfe027c1ac8d7b0dce1a3428c851d0a1e146c28f8d9b005e0edc1568e19240639ec1e684b79a2634946918d1b081610242928523097212dc23d847923390ab61db8e8f0cfe147428d855f04b2014c2c68819103e436c37c882d281211941b1918d1df6392c30082ad0c6503ce37380eb0d1a3abc00393890cfe2e1c0795389800e4e242af855d161d4e2600386e70d1a03cc9c1c6871ced354e0328090970f14b42af855d161e119401d851d0a36147c1b1918d164a1e9c4168633170e480c16b8e4c970f0b5c7094b0f8a3a147c71592031d4503ce1ff803b06aa146c9c18eb3164a1e8487880f30ea634e41eac5190a3a147c1ea8d531a96138c24b8b8702a62c3a77dc51d0a363bea079c51d0a3614bc30080f31df63afa9c1c03b164a1e9c416911508c94cae09482caa22b147428d812b089e1804761c6bd0c5d3abe07580070a3a146c7558ec7013e3abc7618e87222a3adc1b1918d1ca618241d8867f23b30b5c90a51159d5603ac04f80071d8e3abca318ec3800e3b1c37384591d6e1a3433f8ec3076e0eac6d594671d353b0e74f83590a32147428d851f1d7611cc74d920328ce389c6d5805304b2163440c88210df21c5c21b938301053aee28e851b0a3e356c6a583d11a653abe74f8001000a00ec0178e871b561164a338eb71d36181c23983ab27113a7e28e851f0abe1574745ce2724063a6a739c1070e9104ce24e858c81d702fc10480eb1c0e37fc0f681329cab0b446f94e0b896a4faa6eec32b1bcd36be37f85868267027c1fc85ab1b5e380c22b8df7007644b43d087ab0f4a43c43908827026536be2d58359096a03cc3df90f10e061e8441293eb10c637b46fb85551b5e379c14491030d6e0cac173834a9b5f1874373828722061adc17386930ca51fb630e812905d20b2a075c45b08c6146428e86e70a361fb47418e7f1d0e12d41fd80ea8fdb001c3f683b11d563adc04f840106aa218c3d090f10b560f7425e93ff0f4a209c3d58721007618a4144932d282a036412f8d85842644523f6c35510c61e9441387ab0e421e8487884010076001c28e851f0fda3a9c1d88289265a094c70f920318de11cc74947ed813e16ac099c3dd0512027c9e040eb9a5e34d424a86931a71001e0998ddd0512361474581331bba00ec3f6800701d6382c2308ec328762c94a23932d0f561d7c9f883151ce503ae0758d851d1604cc6ee803b000e04f49f8875d0f52511c1b640eb9caa382c75780eb1b0a3a2c0998ddd00761fb400385190a36114c75d811d288e063c1b68daf0f421f4c21f849708e6347c1e08e9e9d5f03ac28e851b0266395410481ed1712001c28c8497172139560758d851d1604cc6ee803b0fda001c22d84611d763b0ca1d944706d21e843d587a70fa61c843fc80d909ea003424b843e9c7f48b49f540eb8fda03ac761800708c251b26bfc01523b103ae6c28e8b0266377401d932b01d60fd41b487ab0e721fb428e851b096a3aec1b1918d08b63954705811b03960b540a240eb9d5e517c0998ddd1d5e514c71f809d1b0a3a2c01d83550fda001c6bf850f28b23b0c2308e0b0316062408e8401225a1e843d586f90e42027401d82872262036406a81b10d42213c075910aa8b304cc6ee94531c7e02749958d851d1600eca1d83690f561c8414385ad01b213a489d545185d6057aa26c1cb10154cae6c294471d15472e9a9929d22592e3e28d851f230d04ce5c78ec303d604ca6b7c7ad0fa6110421f852d07a20e12099cd851d161fb400381850a3235bc321944d272204ca6b7cb8f28b23b0a5c7c7ed000e061428d851f287635bc3d087d3171e51c48e5845b00923aec23994511d3e4cac0af5471800e0794a36ce0b032239ca5c7d43b1ade1e843e98007030a472c0248b8f28a251a60f2815ea8a30bac3f64b8f8fda116c75d811502522e3a6b7cd851ade3a2aa1dcd851d160fc4a1d51cb8a3613746c284670a3a1fb430d844f003a001c705818f1b5e010c765c185011536163f6800708c6382c0c793611b5d335e02e856507112e3e72a861308811fb666b8e8b0fda472c75783f51bba0fc4761923f19ae3a2c28f851908522e3c1d18ecb000e35fc28e850f0a36382c23591e7007e10cc8c6836d1caa1e843d587a70ef220b40504cd78fda146428d851f1b0a37748c38eaf07ee3b0c66b8daf271b0f1c2144d859b0a0fec7574d858a36147c1f3853508064d7c7618cd71b5d04ce0c285190a3a04ca380c7030e01335e003845f031e382a405c28726a51fb640587ec826704cc698480b800e146428e849d094634c23f6c007030a146428e86e70d1a432a050c6090e720d5416c880b023618d431982110356361415e82bb09d2130c0b387ed0fe61e143cd874925fa02848734b8f800e146428e86e70a361a3432793831ab5193e28c851d0a3612749c64007a8a23abc2d580071d160fcc5c78ec30c9e3aec25a946d19ae3b2c3038443001a00141ee87b92259335e3278ebb171e3b0ca288eaf096a001c745946d27d6395466b8e0b05d251a2a36c3f30b561f5c38187bd0f4e0f74001912ca8d3335c70580071d162e3c761864f1d76514475784b507e616ac020912d0f4243c43e983dd27d602a472a8e3f0c3a04a4a084cd7800e3a2c3278ebb28a2)))) (q (q (ReplayFast.packedGroup 6 0x1d743d4836907e6461c6ff42af859e3774116423d9a4a001c6bd80eb1b6e0f6c29985350aaa37dc1aa80411caa37fc1f983690f421eac87590db0ea61d7c9838de70fe2378c129822d015e09fc13e828b065637b4157823ca60f0a14428822b229e0a2c1298d891986378a72ac51b0a3e02c41f74d258b5616b46ff94531bcd195e32b8d251bed0f6e003851d0a360f6c7018363231a114c22b8ded1bee381c1fe83670f561d7c0208ddd1caa08b26eec25d1be50f6e0758db7000e0f6c6fb804b08ba381c5c78dff07ee35de25a851d0a360ddc6978473077237ea1edc3db0c1f2e3c6ff43db80820d6c6bd8d770a1e0fcc1b487a10f561e9487590f10ea61d7c41386010c1e182c3098ded1bba4c146f380a9050a46c442883db07ba173c0d883270bba17dc9835305815e03826eec01500860b2c6c4914f050a377293dc51d0a36181c3048e031dee37b28e0c5ab0ea546a610d91a8a2770b2419c4e398246184c9f345bd8b7a161a719c1e90a1936be89d86b71b5d31ee1d8931d25360da2592c6070c6510d6011815e81d72c940758289000e38cc8e084350746510c1d58dfa886b147c28e83cf1aee35ec70184351bc6480c6fd85ad013a00e428c850f18f6097c6c48e39085210041e38df698f70d6c2d6822b0eaa1d5c87587ad0ea61bfc136860f0c16162c2fa85f70dba1dcc3e68293264601641c4443586b616b404e80390a3a143c28d851f04a608ac3aa875721d61d4c37f826d0c1e182c2c5828d051e17dc36e87cd24f631f421a8c7a90d7014c43551c1a8ba03aa32bc657074e37ea71cc35b0a3a146c28f8c7118da31bc21b8381086a4702719cb250b5a03ac1448039000e146428d851f28ba0fa41f3801b0a7a14d48cc8e39287e4f1c12e82531c664c12a1fc5ad0a32147c3ac8827260b50fc2e74e398b5a00e420184011c72118c22f935f1d8e3a7c75b8dab0c0e0d6c982914e9c7300e473d83d51d060d5c71c8755278e4e2612e8e609c7316b48758753281a184c30383211c961fb47474e33813a2094875826d0516092470a4b2581d6514c6f39453000e0a249c494590072146c28f945f1c7a51741f483e71c72006c2d2853d06b6466471a855d288e1d543ae87530f52181c5928e4308c638caa2fc00728a6146428d851f07ce14342d2845f0d6e38cc1d8913aa8b3100c2008e3d08be38caa23c039278e097471753898072514c28d851f038a07a471e8e2f08060974115875d0e3e036404b83e8a67704a40af52aba5360db26d7c5190a3614340e28d85a25a4a7406c462b9b5e1e8a11fc213255503ae075823f05124ceca23845f0dce1a342d58039000e115428e851f1b0a4f1c8a7862b04a6369c6d98d8d1b36480c33f83b11b3e0f342398d1a9b0b0d643aa875d0f5251947418e8f07aa181c3a9462b80e60fec2d5809f06b200e400384dd278e451c12e8e6127123b743d087ab0f4a160c2be90f10ea61c84413913b27fe0f74a0a80d90d3218ac6c2544f88e63992a23c0eb08c208fa99dc03908c24ceaa1dc3b506d54cee22a8ea71d66181c0038e6904ba1a0416e933b045550be0e2944ea7670ed49d953c18b5e1d4a9c4c5190a3e0db49c1c3a308514abe33f8c769a730ec490a44bda53a0da211fc0eb1bfe08fc69c8df70076001c1fa83a706d21e843d68d7b1aee146428e850f0a36147c957867f0cfa1a1470784531c0611cc697838b1a5234c425f84bd00b2016c20488170406086c53052af9bee00ec00383690f461bfc6bd8eaf8a32147ca1f85869a73001c373845d1c1e1a3433f84511d7611cc701423f9bfe03ac0038dfb1a7208fc6fb851f0a3a480c6f194671b12014c12c802f08a2380c04f83591af616ac7578755278d3abe37c843b0ea508fe6ff83f50076001c89687a30dfe1e8487887a91bf6195c0758d390a3e14749018de3013e0d646bd8d770a1e16ac3a783db0d3a3abc2c6858b0de6175c11f46578a3a147c1d183b50736019c6c4423f8f461bfc3d090db0b1a195c40b87cf082203d407b823e9d5f095c6f94d399bf6001c10685190a3a1b9c28d8d391bee519c0cf845d1c1e1a3433f8d6b1ab6125c58e4d39800e027c01d83f507620da43d090f101e716ac1ee40eb817e082407580f31c0e37fc0f68d389af7147428f855f0aba378c9018dfa9a730fe470780070a321b9c346867f1a722dfc2718d3e9a4b0edc1d58d8928ce37ea679cb7109c63492079c0eb1d5e03cc6798d7b07f21b9c34685190a3a34e48658d3f02a6138c5bf4d398a3634e26bdc0eb000e348e33f938299e7001c7598d230cfe33ca691c6e70d1933ce00384591d4e33cc68983b70756368ca338e929a27146428e851b1a46349468d92f309c6054c5b84cf38a32147428d83b91d2611cc6ad8d6109be34ca5c3c51d0a3e157c2ae8e1f24063a4a292d2af081d12e6297852b285d0f5628e851f0abe1574156ce19240639ea079ceaf01d6001c28e86e70a3e1a340798e7f1d1e19fc15684b91c32149425a83d51d060e8c1d58efb1cf614fc1cc45259c32083428e86e70a36278c232918d1c960c1c67982f11cc10f562af867f06b212d47418efb07aa180440786ff0a47094c2c644b99d1e19fc1ac851d0a36147c9018e7b0aba12e425a8e8306c6463477d8e4b07aa18043a9883f05ae18ca25cc20d0a3a1b9c28d89e308ca) (ReplayFast.packedGroup 6 0x38ac229861b1c4e113c00a811b003a1a746dd81cb1d9604fa34ec51b081214741b1918d1c2621841d58cf31c3215ec020836d0f4e20b4305823d26fa38ac30d844f003a046c1bc83cd004600543d587391d964f4c09f460b88aa116c7138e2b1c6a4452204ccf31c3221841d583d51c4611cc20487d50e061ebc3d3838b097f00041b644099c4633cc70c8b731c3e0fcc4308cf308e638645b98e1f075635e41ab83d50a321474287851f06ce1e843d187ad21e21bfc1c583850972002402d805908121d4c1ee860b0d3a12fc2168a611a6217cc10d858704061a1440b4daf9c264df47154cf396e6387c43086e70af636bc6798e269b5f2dcc70f88610dce15ec1e38daf08b2118c711868d1c6a11cc75d4daf9b1a2184106851d0a3615ec11e819f031e36bc22b8e2308e612d45894daf8a321474373851b0af61a3471a9385219533ce22e868d1c6a114474b8eba96e721841d5835707aa15eca298e11171e36ec0758b730b5a33cc22e84511c56388c08e84730c0e346e990844099e7514c70885ad171e36ec143809d01d600dc70c84011b5d2dce2bd8b8f1b7603ac71394531c2221841d58b731c3200fc1b68b8f0f5636ec39083ff28992dce09c8e27041a1464104851b171e36ec0f681cb078e36340cf8a93831e2a4a25bc861075604e428c851d04121b9c28d857b1a36389c25b8e1f171e36ec0f681cb16d22db45b5849509c233cc5b986430d19346e43083ab0a3a1b9c2bd845d0d1a38d468d84511d2f11cc71144b790c20eac6bc81390a3a082471384b71c563a5c22b8dbb03da388c0e5847316d112de1d586e70af618a433f868d096d3a5e5c78e1f0a3a146c22e8e27078e115c7118473096a345272ac8492336214271ac67f1c55386e17082db1cee0b6c9b08e60963b1ed43ae48619d3e49ec12f851d0a3615ec8ec823d10c23a5c1b1918d08b6116458e8b0f055a0b5c69c48618af647640758ee71d3e49ec01983d506b6218458786071c6a386c72a87531df139562d28e5526823a4a71ac51d0a3e480c71a4ef98eaa484c7264e3590c22c3c303835b0af647640758ee71d3e49ec01983d51c6a1d4c3aa8ef9229d38d62d285ab1caa387a430c35b23b215ec11e886108c60ab2430d1d90af603ac773823d1d3e49ec019851d0a3e21843d5875f229e3be4901828503ca478471a4ef98af6476411e80eb1dce01241428ef91c210ab628e851f0559476674f927b076e44cc77dc25f05b64dec00593aa9d3f4c1c8ec9429078e39ec74f93391a713a7e8ec8efb1d3e14f4373851b0af603ac11e93071dce116c2308e551d2e3a6c89986931d2612d43438c1aa3b30f046924efb9d3e150c2a0853d07aa147428f857b161e4c6477d920328ce019c6928e19074619fc9d08139267e2c7402091d8a7432c3c98c851d0a3608f4235803f231a485416c8b1ca67f0d54075823d1dce01140948e55008200ac70f836d015e1e849e08e10a633147428d86070c123a5c8c68b1c9df7386c5878e9f0a7e14f41ea857b26324cfc075823d1dce3bec72a8e971d260d6c3a993418b5e1fc471a533f961e00f417091330d02097499f5319907e484c9ae530784ba44ca74fd13328e60f542bd825d1d3e4ce416e823d161e118c2308e7b1d3601041fe868718f53a7e74f8b1d226651cc373857b263239ec983823d08c62c3c347868105ca294298cd13304ba010411687570dfe44cc12e83d50a32147c21684290be60e8c2c553079d3e2c74a228e97226600f412e822d0eba1cdc905c11d26813a7ea398e1b00ca083437382a90606092a330c7790ea60af42d28660962f010c04743d58abe157498c857b0ab2157c2ae930724f651cc58b823d2266482c12e8b0f08c611843f683d51d3e0cac1d88e3507fa0a149964b178abe157458b933985b644ca983c55f0aba4c1c98ccb1d22660b4458b5307876e01cc58b82cf0aba157c2ac820d0a321474373851b0a3e15ec89981a30d26065c905868715f62c3c30e930724060f34584845d270a3a7a983c20d0dce386c1829199003a0b2258ec51d0a3e2c72905c2dd162d393612f822c970f4ce41164b1f807a050a58bc55f0aba2c7c74b91330af62c5c12e823d01d63b9c2968d3907aa2e3c5c38463161e4c1c41f88470fa61d7c1168005088612d422f8e9e9a7301041d893a0963f15ec58b823d0abe157489986870a5a116c22c8b0f07aa010469c4b178abe157489986870dce15ec349820d0a3a146c28f8139032206844648b17023a046c74b918d163b39349018e12962f083409c81a10aba157c89981910dce15ec34986870a322c8c28e8b170926146c58e852d0a3e47a41ea9391163e137c5c38e9f230e11747738b0f006e482c9ae4e978a3a147c71192031d2d4c1e29693cea4f7147428f8d9f24063632909c2dd2267147428f8e652406385277cc0af22653b9e28e851f1dcd37fe129825f1b19379e0948ddd809251a26bdc6350082484a6bbc7ad2859349628e851f1dc9195e10686e728d5194638c87b68c1f014c98c43db8a321474157c2af1df22b62157c49509462b5211ec0eb1b6e183c00386571a4a08f4707927b000e35ec1ac880f0dfe001c6bd85190a3e10b433f85f30b0d08f60758db7000e195c11e8651055e37dc025845d171e381c6ff83f708ae35dc70142af8cae146c28f8041055e)) (q (ReplayFast.packedGroup 6 0x38e2887c039221d46ae01c91aaa6430d649db51dd850e477298ec03f28c94c6601d93f8846f0b5c11b4edd87e63b72985c2db27554c1e10a930a9d3f086c74f4e1389c6384a979c039278d195e01e8656a58300eca3245db8abe176a95ac35126fd49f607b927c99db06c46765217850e485a8a7c033229d498612c9408a44301049f7486386aa218a90bc09d21d1484e26383eca3c319dc96051d98ace15a4375416d8ada05b28e3c553220d466e32e82f4a31b149c9648410a22b0fcc1b3510d80de0e6a865c20503d93c6e2b7839c9df301ac1074ee79dce0b5c16a8fd49dcf3ebc17090569d973b2c83582e11f6d3b2e16b82d51fc501f6128938100f93aee8b9824b02e6485a45ed279059522ee45d88bd0a9d275e4eb849713d50b8e15582e29d5f179c2a74e9f81da4b7c9144e9781de175c2084e35817213341f64e238082518270fc0af04fd386e26f92289c33192c34a4e13835633ca708c21503a136ee10d931099e708540e94a9381de49849254a89874e488253cca7908ae2a4c544845d1d6d2a2643084730af60f544308a7919e60eac5498555041a1474104845d08c608f40f68e111b764d7c0cf8dab031e2a22708c23d041a14749af819f1b56063c5804dbb9bb200dc0658dbb26be36aa6ddc055031e0e2c328807e9b5f063c58a4a9390c233cc53c85190a3a082428d84dd152611cc23181ed1aba363469884e71aad363628e851b1c21357628c851d0a362ddc5c484df17152a4e26e8cf314f2115c2aa82090af63754075813903da04e40e5820d0a32146c9af819f1526369a679ca790aaa4d7c2bd8a790aaa115c430845d08c633cc6ae8d8d047a083428c851b033e369c0c78daf16064e44582864309c22c2a6d7c57b14f2218422b845d08c635742aa8cf3171e0fdc7534d8d847a083428c851d0a364d7c0cf8d8d1b4d35762aa845708ba118c679823d171e11cc9af8463041a146428e851b033e35746d18d8d831e2c0458984df1629357628c851d0a3612d46ab8d2f162613ac3278d5d0c863aea679c23d171e083428e851b0a3e3adc755847326be067c6d5818f16022c4c1e88b0c95eb184c091847300824f5a53dc7d3088129e62bd8a7910c20eac0758af519e60f546e2804104ba1a1c53d4cf390c20eac57a857b14f208f422d83d5171e33cc7358e69008211cc2d583f306da1e843d690f1071600241ee84b508c239ba679c86115ea0eac34383d50082097453dd2ab263929e66c6840919e601940398af510c20eac01f836d0f4e1f8c3d587390f421eb409c8dbb08e629e42588687041a0684735808b002a36ba53ccaf5007e21841d5836d0f561ce46c6847314f611ec24a8a7894f7051c09f81151b5e0b6c7354a7995ea21841d5803f06da1e8c37f83d50b0e1bdc6c68cf30f421eb409c84090a36085470981f900b2206c20580ef1c3213bc2718a7b0c8629e270cc5271c3220043f484c09c27085403981390a1e384c2938801100e1fa439481111c3206ac36bc4c30dae1c3270cc20d0a3606845044e138272083426e84671b5e00540d084b89b7704e443083d50a3a146c1c584ad0952002c02c8685027e08546dd8e1189da138c6974dbb841a147429388070e5204440d08a069b5f147428d861b8c36113a6c6caf510c20eac01f836d0f461bfc1ea8d8d093a3aba6c6c191030a1024679806515ea21841d5803f06da1e843d683d50a32147428d851f070a36346ab8d3101160f4400983e91cd136361d5803f06da1e8c37f83d509463aba6bcc5190a3e10b2679ccf31a2706440c78d9699e704e4106819f10c20de42bd83cd0756146428e86e715e62bdc34992f295eb21841d58379041a146428e851b0af633cc09c8d131b360f340cf818f15e62bd457b847325e63a0c321845315fa13847434d1399e6147428d8d131d06186c2278023002a386c6bc8d8d01c237226c6c03d022a46aa6bcc40900ca3b2a689ccf31c36344c0c88e609a27047401e9389221933ce430857b047a116c74184730a3a1b9c2bd86931cc21a1c12e8c1496e718743294a618c264e5a34ec2950656330c29e827a8caf0b6c116460b808612e6032808a896f0a5413c442786560d2a204c861041a146428e86e70af60eac20484271c3212e409c84b71b1a067c0c78af715e611cc9798e2308ae1a3225cc51d0a36147c075823d1b7611645c78e231c3e11cc6878d1507a2340a213c40910c20eac1ea86e70af60104213823d0972388c22a845b1c4e1a3471a8d1289730d5c239836d0f421eb43e984b90ea6181c3098e2b0cae384a213c041081221841d58d7906ae0f5428c851d0a1e147c1b687a10f561e9c3d187ad0fa61ce441687e30dfe182c713869d14c2388c239843f1a1e345c1c5944900b6109c1d5813f239a1a140d582150e1a4ad2530c51d0a360d8c8c684531b5d1a7628e851b023a046c7118ef71c25109e204886107560f5428c851f1e36161c2f984268c1721841d584090a32147428d860b1a2a345c26f8d028c171374020886107560db43d5873902720d9420485190a3a146c2398e2306c64634709846f0236186c2278015003a182c34e82d523d11a7624b91c7027a192c660460b823604fc0c2818f01223632204c86107560de428e851b0af633cc70c83cd08120d8c8c68e1300820db43d587a70e7220b4305823d26fa) (q (ReplayFast.packedGroup 6 0x51c2ab1d277264655863e78774aabf29e40034d53823a4d2a0a3c56d0792011c8eb92911aa505060a38005028155762b583c30b39556e08e811b208d556620a9100a95b308c2748b32a6a300c49a8549186265242a35c66f295933962ee8ce4a8b300d49a84e4d80663932160c6710581111e3378446a88f19dca2354438aee51aa8bfc5b122fd4a4e28992928a4b145c2924659823a196278fcc151e3d3c6e20c8f1aa86f510ca1b9458aaaf094c7fe49d79ff2094c84844838906113a463d55713ae231aaabd557118212744e855578946125445d555580860392aa9c54f114e24e424b892e9e8b0a241428f44aaa33084608849d154d553e2b385f0aa9b0e3c8f0554b80ca54c2aa4c7f70f494eee02093baaa475484a915547975a2a542518bb0aa8b15c412351db8b5e476c4285497a92e2aac24a8aa2a92f128ca4b554387ea4cb2aa0c5ab0b5a4072a9fc15903493b461448ed0aa7b3b4c1da8f5eaa773b5c1d38ed8a72702a49c9553984a23cfaa9bc25b04a23ff2a9acecf04a63b629f8d3f125170104945553397fe125c54f524fa7e2493c1b3552d806601fc8ac822e9de754cca96825d049e3bcaa96d52d1e2d54ce12d825f04a23feaa98c571049154be2b8829d049154b61298eeeaa57181c90a5529850a3f92a93c6090c695496303863480fb014c03e4f1f97f22fd424a8bf2982b3c7c60a552397f22fd42518a9caa43548424f84a11555548655384a51841547e2c285831a853b461428ed0aa3b43440d1525985124962a8dc2851de954661429018a5934b24991551798ee128c55c47978f2e1dcc93b551584ca49daa89c57f0bf154460d584e31c2120ee4bd89c511e626d44c689df0cba139c41d550f87523dfa322c6450d21543656284a118d11c76141871c950b2db42518a84a7af4bd425193d6aa171a640d584e90985457e968915f21cd542696c850caa0f1dfc17152bba5761afaa82c205041602f486855038b6210541f347838f06466a3cdc34d0cba0c34155883d0f161e6ca80d19b03ee0c9aa7fc4ff0d91492610d9248a37b46f420190a0a493032c2769248a87b01741204783a87a1e0aa7ec4f923bd53ee39c88228217042c29354f989f61b22a7bc13905d9521602e9484a9eb010c046518d8de246329c0d381010553ce1d393bea9e30aac96754ef807208aaa76cf69080241d24d0c4a3094a26824d3c9a713d6128446354eb8ade0e8297cc61d05914bc6224848c93534bc497c499d935253aca768495133926a64d489eca9db127ca7549a993b2124c4d454eb93a612644d154e989e213a469a54e78b620faaa72c0ad0156083aa71c27306955386098832d0589537e2d9827ca9bb0aac95b4c159842124c60a54db816e083a191d2a9064553661b1835d08c9535e00d839c90bb1a6427481ab10b9535627584e11995534e1b1931713cd53462d9827aa99f171c2e48cd2a99b13b40e7537984664c3a8e8c6e526f133b62b3859c9077145c67686a1107521760e8885d23a1532e1b1835f092224c2a64c303060205f412454c7840a4412a62c4570799530e024815ea98308741108300a97f215435f483b8fd620eaa5ec5670b354b3e98981a9259d52ee2b385989d5f17ac75754b982b22942a5bd2c9081952d6246848902fe0e72a59c36306be1222313c22106c6189c2a748a7914a229c2a74941927e25042a74939926a24e42a742c1858247f2a58d4b11932124c64554b1893e126464354af8afe16145d74447888e46d2a56c447091152ae0db81eca953040c10754a782ee4b62942cced250a49f2a52c69903561afc42e81d0a9471a6c192473b8f0a0bd20ccc73b033152860658b42a93f008c00e8102860f060418343dd9d963b9c1d783dca93b1b9434651f9a3f2149aa4dc219042e28a2a4cc6f51849525e24b8c148ca301549a686510101525619d82cd05d9524e19f8347059550a6a14837ca91f033c276948ea923059c8cd47138e261bf2a47c215249552360928182810b00cc042548b8936322aa44d0c71ebe0fcc7b154879e3a0fec76c54858aca0e32a41c3f32259518e40c90db06f9511e0c08304a1af010411646fb8df61d52085d0d702150df62b2837ca86f511ca2151238262518a38ec039273e1c7411543dda86e3bac16a8f0a83af448c1ee41d583aa07bc0eb5481807a08aaa3fc453223151f627792d12302075a39fc6f10e7d51ee19d827ea5374a6c1b3547980020da2a3bc06d049550461739410a87f02b4a1f5471a2b60c1a0dac1b5037a0d2a686c5c70b923432a36c1c1067151ae0388248a8d3171c2e48c08a8cb07040db834aa8c70cb416554618946325aa2fc65d02ce4672a2ccac1289b125455e544986322e72a23c4a3093a321aa21cac51932125c645543f83be0372a16c3f306d54eae02493aaa8531d8c3da915ca6f7004c9bd54098f421eb41c553f9866209fa9f7c31306362e7a9ebc49f156d4f4e62385c518714f2609482c8a78f2e7c5d8831315294f060f580e2a76f142c07153ab83ca4f240af53a1825e113a9c8c4a31699036e5d68a95092e2ea206bc0db0006035a9bfc03526fd4e261e1806728714e161e58092a6ff02048c5836a90632134418537b80360232613cbaf180a172c613517f882a45fa9a0c06707394cfe0a2800d01b14ce600d827c80fb00cc03e4e3986b6) (ReplayFast.packedGroup 6 0x3adc009801b080246640c38e871d361edc1bb83c5000e11b6239934c814f376425b8eab28a638f404e80a71d0e115c75b835b08d912de6ec8359013e029c743846d88da07f430a446d8072028c28c851f0e0a1d748a78007064b17fc1e2842e830f028c3af87870455029e051865d0f0e4cb2051c46d096e1df475587331b5619842ad8e8700820d541928d7d0a1e02fca1683f30f421eac38c87810f364eec041937f059e061410b93ab1c0e07f40c386f9014e028c943479b8e6636ac3c3c25b1cdd1e0602780532abe05b4713477da8a612da399c51f0e663a6c28e94748e6712dc19287092abe001c12983d50cc2156c74387330ecb0d9c3d087a321b61bfc8aa837c8e67514c75583f51bb21cc605791428e130f2c37dc5190a3e4dba330c55b1d0e0e8c32e8dab1a4a0e9474d465d8746147428f83b50752001cae68e9a8ab711b419284571d6e1554106851d0a362e3c0258eab06ee4d7c23183b91b56381c0cf8e9b031e156c2398b1307a22c0230ac4631c0d156e6d584571d6e04e4106851d0a3e063c239819f16190c9619284b7850a38f2192c32508db0a246ec43259d8e156c17081fd28a63aac1ac81ff015e11b41928e530cba1de433082bd0ab2185419084b71c4d197605782e1007a1cbc3aa822d0df619743f88e268df70b8401e8755045a1cbc05781fd0a7a19747138295198621946d5465d807a07f41288dab22821d82192c0af05c200f4a298eab06b207fca22832b1d6e09fc13c85a50a7a0a5471386150ea61cbc3aa911d045a071412883248c2b147428f83d50aca001c74d83bb073111b62ad81391d0e1854729944508d918562ad8ec705c200f40fe94531d560fcc89687a10f561de439c875f0eca2c7c116830f1cdd16165c395248ab7381c1448dd9015e44d2192c7611b5507f608e811b03f90bce003825d1cdd07fe304860703fb394ca228eb683f7181c22141f7854a10aa0ddd043208e0eb49544137837604da0f7c25f229e49cca0341af8df608aa0b5c30d0556197434d86ed0c5a1e043be884b10aa0b8c34486bf007a13740b58795262645ac193832503f207dc0fd81ad035e16b4142919b0f361e1c3c585f50ab607bc2c2825f04a607f409f872f0e661cc441387e10b9e13ac25482f30ea61be430a84730e1107f6251849d05e607f43d987af0e0607fc40742f3a3be24da0fec1fd0fba1d440ffc43f0c2907f63b6800f04da1c242ee838483df00f4115875d0eae1cdc37f813f094a162a0b5c62d0d361bb4155830d0f02215435f84dd0cba212c344877d05c600f409c81ef0e461e1417994912336094c2af81fd02c207fc0b5879b0bea53ec8ef9500a9f713bc24f813f29f6162aa80caa7033e01cc0888a2883df0c3415581ee8f031e043c89500aa0f541c3ca46d1abb230243688c070dea14a460146d1abba300c37b86d0abbb57642948c08abb31bb43778c070da3301436886cf0d960584aee8c090de2300c152916717722cb48ef8423144a03b426e84f917fa084c60081ab0e921fcc3e884c319ca10cc1bc84732bb1577636886cf02c214a46018a25067e0d24152821b17ca2e945968bb903520324aedc0ed250d57665ff95d78cd61222aeac66d2ba717fc34955d18c8e18ec2a755cf85ce44baae6c56b0731571e0df95c6ab971aac2a783e109b157262b59366a32719ac8c955c7837600aaae2c44528d64bac24586df0ce6081486a854f07ca136aae1c20709b532960e08ca48d571aac357854eab83111469a55bfa70e0e1aadec2952885000e28b8513000556eeac881cb0f7e1fe427a55b98ebe1f9aadbc4451a550f663af83d8ab6b00ecac887b906d156ce28b8513015216bc1ef4d4d8a2e144c28a85111aae0e3c6a653cf85be4f3a3fad5970fea13caad8c0b12285207e3f1881eab5f1d743fd84f4ab5b02c489a55ab81620382ad4d5a906d90f661708e4c80071ec43d687bd0f420f640018368ab534f0c25355918a2e144cac855a788aa374aad2d153242d48b61b6922d2b41568e303843cab43181c2898515087913ce289851109e5567e28985150c0e567c89644f38d7a13caacfd22d0879567628a8511031e12a4ac687d30fbd566e9c3958cab331f8c3d955978a2e144c2d583d6a6d3145c28a9368ab2b1f8c254559384ba195aac8c09f07b1563e01f8369245a56362898515023a10fa3fad0f10fe904ae095802aab171eb49a653b380aa0e1a052d0eb014a09bc0d686f8a5af157c02987a12766436c96b556181ee5582ac4c66d0dd5506605d94188aef01c42bb55878b26163c2a75585802e009407054a1819a52827acc2d71eb115de2bb839cab0701ec03c89feab0319cc24752d586664b52994d279058d4aa62399428a1cf06a487392a9265155fe78083a51dfd187e311861f0dd555f62b6824aaaf708441098a04aaf3186430b86ea83a7084c06481d2a47703dc91d48598bba08cc42c55778cd2199c2a755758b2e1a4a073c5910b2a039aab9c66b02ee4afc35181a1008a55c61e087828db31b642fc556f8cd6123a8e5c401239555b62b986eaaad747642cc5569843a0a8aab3d1d30545186e237861b08cd544e2ec86f32a2555862ee93232ac20a4a9abc51706a217749ab8292aacb1ea41b34831906217e23c1c067011d07c62da83e683df07c40f78782a8e306048f091192886))))) (q (q (q (ReplayFast.packedGroup 6 0x41449fa905887070e0c2288e0687070ee482840858c0e1574239867f08821f543e986ff107e508a03fc07f010a114402f8013006e0a2417083830756389c30391ad094a4cf21c1c07f010a11441ab805f00260b8406187550eb61d5c3e9882d0dfe36ac713811d0c0e3a1c6ec83830881389e86e90629b5715746d54dd98c0e4e94a92407f810a114422e805f20ca01fc78583c7026f006c009808e810b017c0098403010a41a42aa845706ee04dc7139060810b100c04281370aa6419c17080c30aba1d6c3ab882d0dfe0eac6d5c67f1b550216201805f07f6416c05d9013050e01540c78dd880bf0fec20180850a7a017c75b845108ae416c83485b9031e404c1438e5320a601546ecc3ad1bb13ade042853d07f63adc82c8f0320a2394e1dc8e5321f53c0e02f8eb7080641840c7845d20ca01541d6931b20753ade02f80850a6a14f41fd84031d6e389c1bb801100fe3b1c1ce841320b6117482f407f831e04741ad803700aa0eb403f4e27831e04741ad803707460ee4763805500ff11cc713852d07161edc39c8719001e04fc060807e9d8f414c22e90569d6f3b1c02f4e27831e047401b805508e6110471387dc9ca7004468dc4130739017e20180850a6a04dc228845d0b4a0fec9af8f051e063c2c1ad811d00be181c1bb90fb078a3c0478484730aba346a09bd35f1e0d02162018137010a4d7c7298f0708a23c12729c0851ca611441fd905907d6104c82883ad07da13e471e9063078a3a5e2ff84309ca7100c1fd808520b641841f584571ca6104c829818f075a01541448dd985c2030ca96875d01961cdc0a04085826e0fec201811d010a416c1f683eb26be12cc20384131e0e414c0fec055075a11cc74b4085823a04dc1fd845d03fa0e8c042935f078a0ee47858f031e123c0430383eb0aba11cc2038dd9088102160fe83a308ba0a240c78085235a0f1483541fd88ba04dc1bb805f1d6e0fec763905f03fa415a763c289031e46b275bc11d07f60154743805520be0fb41f58473075a12cc2038e97ab7e10fa09bc35d07f6100c29d85550aa60dd41b881370056013c74b905f20d6394c1f683eb27ea4194259840720ae04741d5847328053a5e1ae83750a7604dc015804f06e2154c1fd84031d2e030c3aa87ad1d6e114482d90671d360fac1d5939c9d6f0dc42a9905920c60fac9fa840720a23aae1d5881a9d37416c9fa90529d2f0d741ba853b026e00ac0278e87823a0d6c01b82e10186443c9da8754826f0dc42a985550a6600dc1fd84031d0e04dc82c905d1d17417c30382890cfe0b8499e4137803a045409c83ed07d612cc09b840702f60e7c745906520d6415c1d5855d08e650126eccdd90fa93a2e17080c30eaa1d6c3ab87d3105a1bfc0fd906320a219fc1d5855d1b553a1e228844d07da416a737c2e12355394e82f921320d138f60c780849c4f1ce438c813f019601fa703c3b920a5021601b8289229e097c3ae80850e6e1c5c0658083001604fa6ecc7af070936aea1086369afb15442a9904c8e1f059c38794909a4b0854271919f251e130a67dc6430d912e1e28e927e961b49e41664b018c0e04749aa47f1853609220f9c487074104ae022812a82270a54a0d87f0821b04340f98112926f0d3c0b38748916b137c1e888b4916f03bc9568e96916b149c94784c48f0f09e413d80230f0d219612382450a7a4ce2425c2872049208e13c80b329b51e6e33686928f0f14f42a282cb29911e063c08a5106362f123c0c3150632301a3bec8b7116a00aa399c6e52a960c12384d48d041d034e94e80d28cc34bbc64e85cb1ae5197629e85350b3518562a1853b0b35156e299839e8a1f087cab444b7a232433a1c0d1e12886511a1b5c66d24b90bce2099388846f454497941ff8abe162a0fec41307d5051e2d685d0814f027437c4001800235e2051c51d0a3e0eecae640018be6029c0a38e87096e07f40009227000d00060a38e8701460f542c5881910461eb43af822b229e000401e8dab1c0e519c22c8e9b1d6e11cc1c541fd8a32147c9c14147814e028c0a38dab0cba35e42f981fd06d64cb43d28251104e389c9f085cf1c7a16943f841fd8a36147c8c383f31d55051e02080a30e12001c17983d504561d5c37f81472882162a0a3c3a3074e349474d40a7814e36ac0a3870905e5051e0538dab0a36147c2ad8e87028e3aac1f3853526bd051e6ec809f014e36ac2ad8e8728ce3a6c01c80a3045607fc0a381fd1d8d07fe99b80ea83fb07fc051803904561d6c416875d0e6e1d543e990eb013e0d5c6be85190a1e147c0fe82e10e0a4d2c0a28635267a017402d80590422071c3a582030f261e2425192fd046e394c989944523623adc71e844106560e0467d41478eba519c74d83570c2a04e40fe870500ba557c0a38e268ab7376401c80a3030f08ac3ae87a910c5029e6ec80390146029c76381ff030e3aac25b822b0eba1ea42ad8e870cba0db22adc0a3007208ac3aa851b0a3e0f9ca2e83e90b4a14d475b801306b60ddc3a983c507aa001a25bc51f05e60c9628c8324830f376428c851f030e0bcc192c5ff0859061e04f8359030e00e405185190a3e08ac25b87551d0e1be40fe832501d5029e0c380a6896f028c32e9542830f147428f805300aa3a2a053cdd9014e061c1fd8eaa830f00e428d851f07ce51741f4853d0a6a) (ReplayFast.packedGroup 6 0x1ed4416874f0b82431481a4439a8564d320c9c0c70746100402f840320920fec82283cb077e3bfc8218055087216e405d91012832484c20384b3208e11cc1c387b30e06568c02f8401018e0f2c77f83bf20860fec8228403209210e42dc80bb2426411c88084070746015423983870f6e1d7c2108e072ab2064c2b08fea8873017c20080c7077e410c1ab83cb1dfe015401783a31c96100c82483fb208a40442d684391fd6159437e84c71b5604bc81a81070e221eb43a9915d0c023b9a37ec05f0802031c1df9043202210e47f585650bfe0f2c77f80550746411c239838b0ca31edc3b695a48873100402f80c707963bfc01784390ed61c5c1df904307963bfc02a83a3206a065c12d8082887317fc0ddcde9054d064e725904d1afa44248f94133885a0fa42f984c7208e11cc8ae87ad1032094c9df410784aa4dc2082d4a11461031e02f840107f6411406380b50172006c72584032092083c082904308263c6c21d839d090e14f41f384cb0dd5041602f840102663fac3288eff07f6411406380b9016a392c1078161017640440828e47080641241bc81930cfe4134229904708e6041a0c9c35704b2014c01785ad050e20bca038193103243ac3d680a5242e503c146828f0a4904ce02f8401020a194477f813304c240d2099c05f0802194477f83fb208a15dc8218055020a0edc01781bb08721dac3b487b50e2e1bfc9a68133010510e6200805f020a0fec82280c7017640443288eff0aee410c02a835704620edc01780b9016a392c10781bb0b5a008c00d809703f637a474d940f17e2091429f87b70f5e0f8c0c0844f001e10e4407465180be10041fd9045018e02e47258013248910ee209910c8377157c2ae8feb0aee410a063c05f0802031c77f8105076e3adc7f5825907f6411420190491d8e40441438ba2820f100402f904706b60edc12c8053005e02747238e49208606ec9a68651051a1edc3d681070eda1c2c38c800f1032503493093ad035a1c3ca0340c780be1004201904907f6411406383e909f210a2063c40100be0fec82284032092041475b8feb1d8e404404e855f080e104c821805d1e063b7c75583fb0802017c82284032092133410290471d6e3fac821805d06ae041476390110b5a02742af87af101e122c1d584731a2a296421d80c70df93c0e1ab84c72426151422a8fad006e3c0c3ef8eab0f6e003c08a844f08a611c482683ab0cfe12b40c280929e070d5c3d686f9071a0454773c471089d3b7e02f84011d6e3fac1fd90450826410c02e8417080e100c82481051d8e404404e809306ae392c88f8fad006e556c37e87af1d553b1e2dc936b2426410c745904705160eac239825328513ade02f840107f6411420190491c0e392c8b9810500be100475b90eb0eaa4bcc12e90349d6f08c41fd840100be41146f48cc31dfe07ec75b8e8b20213ade02f840107f641142bb9043020a503c3db875f050e453a21cd047092210e421d8d1483f70fec200805f208a101cab0910103f537a602f840105160a540fdd21720210416200805f080641241fd9045209604147d68de91fd615b42ff859d0a6a35f414488490eaa43ac3e98e9b07da484c259955b03f6411a74dc3fb0802017c822801b017609248088e878516485a703c5b509960fb22bbc4130aed164e2c995769bd3017c20083fb208a37a420b8e069bd3017c20081051f5a100c82483fb208a37a4821856500ba381c2038e87202216e405d9419242612ccaad904708e650041c64e8b817616e413e4e878802017c82585ff0802017c70383fb208a105411882631ca70a8c1534e3dab2a1eca703c42b00be10042ff904a9bd3017c200904b1c96100c82483fb208a104ca1c801b00de0fa4266820e9b5702d420b83e88ac3094497941058802017c082904a8707132c0f8411f8bfe1682082c40100be392c201904907f641140828eff008a0e0c3e08535023d0e0e02f840107f641147258403209214f408fce3524890416200805f0806412422a8461209a0fec822811f020a410c209856b073252d433593d0820b100c200805f20921154230904d023e411c30383ad0802017c723810504a2389c7f5411f8802017c82386071c8e0fec82293f520860eb4082825b2069017e201811f0ac236ac201805f023e158470383831bd23edc7da855308ba11447dc8fb3075a181c08282511f2e389e2b687c09c0f36ac7db93371dbd36ae8b1845f0aa6419a2b0c38300be100c6d583ab0ac136ae7da845d08a23ee47d985bd875602122b0c46308be1164834808520c1047e1e283a30706017c201811f1f6e3ed42b08fb3010a11747dc456180be100c2288fb4823f0f141d183830806118c22f906920ce021422c9060820b11cc02a803907f64bcc3aa875d0f5a1f4ca09871707160e1c22093ad0102158408f8193020a1492042c4730aba0d5c33f8607010a002c1c587b30f5a1ebc4168819101e16f4317438380be0fec2018383077236aa1c1c38300fe36ae7d7845f20a50e0e82d845f1f6101fe9fa841306ee0044009938f0739017e1fd805f002601fc1c18dab06ee154c82a93f520b936ae1e283b920a90e0e03f838307460f1c1dc8e3d1e010e0e20183fb00be004c03f8383006e04e41bb85551b564fd47638ee70cfe37663038289267936ae01b8e8a87070e0c1bb8e9b08a2)) (q (ReplayFast.packedGroup 6 0x11d426148d384364b7c293447d902e11d423e910b09851f1e3e38f8b11f521e682e8879054a234c283901291a7263c46d88d30446233a4c7c2a5131d24ae2e3892a931f0d1c1a2898f11f5270637989c09527479429349c181de175c2c09236931f23d42e388d2928b0a942164879a0ba438c43c493d86be0d8c28a85171172414c4e0487990f22514152893d125717144954879854a21e4064821309ba3fac1b083631526271c077810f0e4a1a940e9924b0356263c65289e0952721e4064821309ba3fac88290fb0b8e27345498994a20b171c48a50fb8676088c2e3896ea1c7438c82e50f984be54e2871c2a50a0a404a86ed22f1c2521e6152889d10f2172444550c58b8a2282833d1df085d4176833905ca143054c23349f3a14227b437b89f2a1431bcc37a89e8a0b7152c29c835d06c6119c82d8464a0cf3fac152916708594176013801901ba41727c5cf8b13e1418e014835d00320d8c23384650c96057a7c9c0c925c93e2e27189e69eb33d647c94f8586c20d8ca134f7d81960d7c1b0836309da49247c28f8b1efa1bd437883d108e627e44f389db20c319ac975505d9fd60d741b091bd054a26e449585c7137e14a42164663a5a21cfc33147c78f8e13a427789de8f8f23cc27088ee8f8b1f143e387c9100e512c207505b82ba194a82cc35f06c6414e0bb848aa09319aca5950139fd610b2808c64329b13fae2f7835f06c2040420e4fb586ba0d8485089b49f6306dc95c4f97a51a493493b4f6f820243e278dd45722b604c48824f098cda0c0c180820d02fa54bc3754f0782ee0682782cbcd153212845e14f039562128461b4ee79dce129424f8ad89dcf33042518ace9dbf15cc33b93669d8f447c0f64eb7842a3aae27191f89d3700e40208f6e9ce715cc33593669c8f5394a544de98cda4c526bed51718e5349629a93a8963f04d488c4a318cd64bc2320c6e50d2518e631c86410a9d219e020939a90975184561480f81f202e410747db96662cdc2518a7c8ed3525caa8470f98062a7c2518c068dfb15cc33583a08ca3027c06a45c189462aa22b0c189022e2c7a242c177090719ac246447f835634921f2c21509c6149a183c56d037508ee8a5836683f71fa40fc84c2837705d4a3b4193a43e050209dc13b0326287403d89fc832701e403b8a9482772e8c5188075156d04ce33b83068243212c7b5410785564b1498492b681a3065c9d640c780a6041a02fc0c70746100402f83fb208a064c82581211dfe0f04821855d01a2411c239813302760e2c1c2800b080e0f9c25981bb0fba10fa0ddc0c70746017c20081211dfe0f04821819320961574068904708e604ec1c281bb0eda07ea09dc05f080206ec7f5847f1c960fec822813b016a083c00981211dfe47543db876d1bd2022c0ba82448377100402f80c702423bfc1e0904301a2411c23983a3090904ee099805f0802031c0908eff0782410c068904708e6064c825855d07460fec82283eb080e0e143d68819027608ec7f5413b818e0e8c02f840102423bfc1e090430326412c2ae80d1208e11cc1fd904502660fac20383850f6e1db421081ba8267017c20080c70746048477f819320960f0482180d1208e11cc2ae83fb208a14f42dc9011027612cc0998feb19860a2c90b876b0f6a1f6c1c5800b087d04ce1fd840100be411409d83e507c2031c1d181211dfe064c82583c12086100c82484f9026504ee1fd840100be411429e81211dfe392c23f91d5018e0f0482180d1208e11cc1d18dab041e04ec1f4801309063fac242d15d21de08ea241d1d702ea022a11dc40100be048477f81932096031c1e090430aba0e8c11d90348277017c20083fb208a16e480881211dfe031c1e0904301a2411c2398193209615741d1813a88ff017c20080c70746048477f819320960f0482180d1208e11cc2ae840320920fec82284cd017250641f490110277101c210865107090346200805f0326412c06381211dfe0f04821855d06ae0e8c7238e4b080641241fd9045098e50646d59011025e0a1c04e8453209a19fc23f81a7040a02e471a83e90a8a101c22a844f1f5a11c48f08037070a219c3db87b31fd61db439087e300ba485c25384ad001e0a3409d92db01a111fe02f840107f6411420190491c96131c6d5812f08a64134a0c90110326412c06381211dfe0f04821855d06ae083c8ea847f07da004c0458177223e113c7d690350c024e5c41f93ce88ff100402f8e4b07f641142019049098e36ac107812f2a0615142da844f090a1baa090c193018e100402f8e4b080641241fd904500e6048482384c71b5604bc1e6841307d20f9c05c85450906083a090c05f032601cc06383cd00be1004090904d06b610cc01781932096100c82483fb208a4dac209901108720a1c04e8feb00a611fc37c955b096f11847d6447f8eaa453a090c35b0866100402f81932096031c1d183fb208a181c090904326d6104c808867f08723fac2af8259272e438a21cc4b724050486303840100be064c825812100aa15741ad802f07f6100402f904509665064808809d0b5a203c3a787af0e0a10dc9a6412180be10040c9904b00aa1574303835b005e031c1d18e471c920fec822843908fe1584a0784072202404404e85ad272e47743a787112ac20a34991870504b21f440908e7301011586303835b0f66) (q (ReplayFast.packedGroup 6 0x45f20e8c35f06c641648248491115e25fc25284a312e625ec212850512fa25d42e2898081230d741b18091059e07448249059096e0934363846a849b152c29c835d06c6194c23541d181220b3c2a5853903a219ec12691e523cd0936048846103a200842a08879050609342a582cf00520b241ae835f06c20d8c44086831fd240d47a89039206e40ec02e8565074a4b0423994089103152c167802905924104440830d12ed0a0e167801903d200a40af84610a96224c165949305060caca6589db0c5a048418b8908912721e490091f48daf141c4774437917e125c4ef41d181220b3c2a580290a72151c2a0843703a20b2414189d9117619b42f8d29108c21a42141c54b059e00a4165832b06420d7c36b84610be2224c456892505063d8416d8f2c924b0d7c1b08fd305b641e2456d01b05b63e8a449c35d06be41b416d8fc88be311cc2f8835d06c20d8c16d8f311f9a3f5c1418fa48daf152c167802905960cac190835d06c20d8c36b889308e642dc7c79031050642a2449c35d06be0d848588f81213a0a0c81646d786ba0d7c1b086d705ba41e47b0901b20da0a0e04f92c1050616bc9d787a08daf11cc16e85f186ba0d841b190831eca407c838809f07ea0a0c2d7826f074a1d9c1b341d181220d7c1b181d10dae118444082dd0be122061af836320ca11cc82b41d1812222044ec85470a8210dc29c854b117622b423081d111260b747a8491d84264b3a449c8eb1262032444941d183a23d72456d1ff12ee0d3c47588ad13a613e44d889cf0342144c0d5816110f22554449821301da032c94348ada3ce0b3c29086c722c5220621b8091059e13742a585390a8e15040f485070a02142c8f3862911021b5c4ed88bb13a6273c37892910d3225dc35f88550f224b1419e89869103152c014833d05951b5e1af836311020b6c2f8d03708e640ea21bc091059e152c29c85470a82061425b91e70c521b1c3298437092e17c48b389f1136a172c49c45f18936125c1678185096e17c448e86d711030d7c1b18fb308e63eba36bc361032204f44b245f1859e061425b91e70a9614e4363865300520b24165832f0dae04f447d85f111e51b5e1b183610a960b3c01482cb194a061425b91e70a721b1c32982c90cda18a426e86d711e6277c4f889a304225294aba86ef13d11b5e1678185096e479c2a585390d8e194c1ae83610dae26fc48a831529111b5e2a582cf00520b24165832f0be31464ac485470a8221e4aea85f1083e24942e389a4896f00a400c91ac886f024416784dd0a9600a41b08363086e0b24165866d1bd2329419789db139e1e6c19e88eb027a0844a5286ef0de227544e985190bf510de048835d086e40d482682db096d10de048843711d607a44d884011ea20b6c7934437830a0b3c0148019038a04f40af8fab062a24220e8c05f1361024626e835d06c210dc45681e903a21b5c17280911102417c7ae89912099220621b88ad03d213740e886d7012204e42a3854102b214e42a588bb11d62524172835d06c622047a9904700723762440c35f12d222041d28f5513230fd44d84969a052181c3199215107e001453d4949842213741ae83610946274c27c85051362273c4ed86ed294a1a0ca444091915a10dc0f484dd03a21b5c0ac82e502720d741af836106c612448248091129223dc45188df062640d44b2cf5120720fd44734949a0920d7c1b1849112ca252490f8f50929300842a0833b068e21e412689490d063fbc12793a292cb41241ae9035209a1a0c19d8347129323244fc899104224b3a048c15900420d7400c83a301220e941d6808d1dfd02461d1835f02b200841ae801920860ecc0488f0091030d741af8361208a0e9482746d7805200640af905912cd07462a5802906c20d8c7a482e511b60b241658ca512d2074424c8a510cda1a420e8c9490356145409c835d06be0d8c440821312ca074439e86d70e1a11dc813909892930d4443c8948a04f0d7c1b190271ef51b5e3f4851508e611ec36b4f499e9224741af902908e640dc82b80410d0654aa814c363243e3d5a813c0c927e13d2648e835f06c20d8c24c83a5209e41447aa90570c0e4844960491d86ba0d7c1b1904708e6410a456d1e7086f152c01485390d8e11848d58653234e0b24165832b06c60d846528969064241244b3891d08e610dc7a4904912ce11cc1af88ad1ec23cb40c8922e915b41244b39291115a126c90f4f4986ba0d7c1b0906d1eda409c84b8fc9032200e41418143254646c248ec36306ba3d248148f71050624727a4d27306c64fc490f82851e9149ce8248967093648be94888aca3570b9c8d3c35d06c6469c7a98fad206a556c0c891aaa34f48bc8d38041074a49cc90f8f26a4e704741d2836d23d21eac0c8875f228e3d428d3c35d06be0d8482790431f5e3d5481b8041263a469c905522f86ba0d7c1b1904720a23d5c1d2921f85124fc2909c2090dd547963638652a3bb01041f893ed1c1546b60f4815e860319b4180519ba1e21e8496041d582b211aa084c1d5042604228aac9f109ca277a4b2c0ef22aa25947f58948a2c70d841b1850d194a0d2a8aac0ed110145060199151045544162d583f30b9d43ee2ec85d721c725447f589aea0bb1b7c34844b5896a4d92809c56528793e2e013801901c1263e26f9284898703b410d810e88eb) (ReplayFast.packedGroup 6 0x277c23287cb093618a4321896d10f2268c4f889590d320cf449c898d04ca06c4194879110aa0a0437789e90b2e1e6c4bd830b020d0a064ef89f10d321afc8aa89b483ab00841ae83630a421194141849703aa418c3218fb1119610dc27086f10d3218a42a585390a8e150443c88ab067a1afc453828111610a0e010836306ba1194314854b0a72151c2a088bb0946276483186431f62276c4e784e10de21a6443c8955067a1afc49889870503215413292e68407230c24e89ec83ab125424b88c880433e2c01041d1840a06820b4c4610d29058625893c306d103c61ae836303a90086010809101e104861bd8ce481eb175c2ec89c51fd62562010c02101e213741ae8363136a125424989bb133203d435b864309fe1fac23589b3042a04e40d586950b2e26e437b91f881eb26d426e835d06be26fc37880f51372165c1e6842100e626bc44580ef04362a4a07ac92b137d00860788091096e14140788021084a02444df888b137243ec37784f913661a6407a851509ba141c473821303564a4c23e40f581de03b4871409186ba0d7c1b1816102d20fec0e88f70804303c4010809101ea141415489990932137428384f911ce26ec4d989bf23fe25d4445816f069e1a640d58213024226bc7f5842312a226e42ec80ed0dde080a090c21302de0d3c0d5851501de0dec3a487d119ca0d4a07ac0f101ea0484282834083a311cc7b6416986ba0d7c1b083630e95058620083f302c104861ae835f06c2108c443888f06f613e444b83d10506058207ac12101ea0744211850502d1074628388e882d3141c0e840f5824203c41ae835f019605842828169050211cc07a428186ba0d7c1b18f7b074a3dc20b4c99b1356108c0b4412189f203c409086d707a205841ae835f06c20a041bd82838802425a090c35d06be032c0b083d1133e0dec07ac3f31ed900861af836101ea108c212850709f20084090849b114622fc45c886f06f60f440658f78824303d4212802109f2108c4cf82811336221c1e880cb02c103d60908505004203d424d89ab02d317144d240f581ea2312010c0290042009c00c899909361df2090c4dd083e04840b485070a0a13e414189bf11ce26e4445957b136626bc3778699035643ec0778203096f0d441a9c87912a10a0e44982830683431444e4283915e0f440b080cb03a323d42e288fa82c30d7c1b083631ef211cc7c1412180420064014802710fa1df207ac5c5119503c6090904920b203c40b0828300520084013801901ea1df20b0c35f29660d841b1848b040a1b7c26d81c502c2143482c80290042009c00c877d03a208441af94b30dca0d841b1848b0416107410286df09b60d3c82489bb136626bc4df84a50a2606ac3768699133210944dc888b21f603bca2f41618a0a41640148021004e00643be904901eb26d425189ba81e30d7c09094b30dca0d841b1848b0416107410286df09b607441a7816120b24124248809109ba0d4c1ae80f5098227cc25b8701038a0844286834113da278c4e483e507a2200474d87e901e10d0610881c506c20d8c26d835306ba128c4ef89c513d206ac1e885d71d3603c441d87f306821d1c969896c898303d409084c10a0a52cc1af836309161b941b0820b083a081436f84db03a20d3c32a916711de23a447a88fb10e6144c1e886ef0bae1a6407788170f9e496a260c5050242024407a888129660d7c1b1848b040a0d8436f84db02c2074426e88ad098222be4f385c513c122b61af94b30dca0d841b1848b04161074449c9c70b8a2732260c211069e1302440d05910fb23142e28505119503d61af812129661b941b083630916082c20e82050dbe136c0e8834f02c2416404884dd110203d445f88b910de084c26040f582420d7c1b1848b01ea1094048888103a20d3c0b084dd042221f4260835f06c6122c102836129661b7c26d904913c612944cf44c186ba0d841e88e9b098121f61af94b30dca0d841b1848b04161074824899b094a2722260c1ab0a260d4c07887ef0fe61f343a4932301de21e443e40f581220484440835f29661b941b083630916082c20e82050dbe136c0e8834f02c2416482484dd06a60d74380821101ea278c4e483d11d3603c43f787cd112503d60b0835d06c2128c4ef89c507a23a6c0d5851304220d3c1a980f10fe61d24077889a81e306ac42784c10da6048c9a185250fba03c407a800e8e030d4c1ae83611186232445f88b9127a1bd410a81ab07a20f9474d88010fd21c3426080f101ea048c38093429103220425bc35f29661b941b083630916082c20e82050dbe136c0e8834f0caa416482484dd096e230c45188c9117e22e449e86f50a160f444658699257a205c2ee8879115512de1b190490a9614e41ae84b7094623cc28583450ca607a423544b786be52cc372836106c6122c105841d040a1b7c26d904913da23dc4f189c9096e0f4440087c911274c8c43c895c9103416482484250502220425285071145220628388f68503141c4714121812204844ed89b10b9624c2090c0270a8e1b1c43c8347067e259c140893105ae0b4409047eb91ce142c4df47cb82ba192c8f341d58c9607523a5d09f08e6425a23ac0cb1d3d080e28982030e96205c3f5847488ef0f441a8927d0bba03dc3e585250fd611dc26044b78432142c98889f88507141c473424d87a2)))) (q (q (ReplayFast.packedGroup 6 0x5c3ca834501ba087410f8881850a0a2479b4795911206641458221004a087410f801723ea0a9c44582330f2a220419e80dd044621fc46c80c9050a3cda440c22312c51e560cc8233003e087410f80170642099411187951fca2204188808f0b2e2942445c22312c11e560cc821d043e08cc11187951fce09747f24889803e005c0458880910f046c30493e69103087410f82851102094412d95289103087410f8ef5049e3bb243ec6df067121ee01d836890f3165c439c66b0d2521be7f28253204521b679d82531ed1215633d93d6849b1394126484f87ea56d241dc25525ad20c635394fe8fe7010411541f38ae607ca3f5c0af25a901fe1dc807e81fb0064145819901f9028628980a08f9708548fc47c789d252923cac19912c6099448c478d80be3d4a3bfc3d12ac51df6271884e8e97032c4934747a2a606623a2c2d70c124cf23a0c0cd11c91cee3a084ef0e751d0647684e111e11cee27489dc8e6706dc28092568e27088410e83008e03088410e91f48a97088410e81330a9a14ec2a4854323ea0c04463454782ee55ba11ac6430d29089637b85d7246a4a320ccc199044a08d44a2454188f22242287c2851e99099e10f8ed0846b066411a82a504cd0ad687c953484d33cec1288ed284cf14a4133893b0b9627d2133c5c90b8a250a11ac2352b0a265c444801f043e005c0478905124e01e47684235846a099c29489bc84cf171c4934235884a26da112c1010bde143a0ccc91711fe089445482671296059c2a38541129a087418782350446251c1a3834512be235432587132a6e04e42a58198846b099c11a894a84cf08944548221043a04cc4a98301093a256a112c221043a08948fa894a844b151c2a0894d004a087400b82670e02251c1a3834512be235448b8269262621ec06e80c911fe0894178864b1e8109a62a0894d0e02251c1a288d503520d1c4af89170f321d1443d80c903a64c1c26e873284cf23fc11ac95b062208962a0894d10da0884012821d043e005c48b887b0446251c1a288d501ba032479d8f431ea209a413382b7056a089411a45478e76151c1a288d48a8f151c4af83470e77251c380c917044623fa2a3c1c50442007c012821d002e151c38088a90602252c48b88ff10f60374045830f019201d47694733a3be255a389c221043a0c04176894b128e0c2c155813d1f551c0635b86290a8207141a582210dad151e314822112b618b44a3854711521b5e0ac82ec8a8f151c2a5c4f1129d151e47f895b044208742a3894b026612744a945478a8225344ad831b0442059c2a394f7033308440cc91fa8a8f01d443d4541867e245c4af85cb129d0a060e082808a7317a415145238cd6130695f81770d46068425bc0450f0511f65168a27092a28a223bc0190c861b7c073868c886f2b6c2e38adc86c702c45b043619dbe49721afc5e50e650d762af852286a719a42bc4341807e0474a12836c8653011c047432781be2d84021931e85c7143430d428389fe1362140c221043e1acc19c4203888a1212085c21509da032c08541d59ed20e9c7b041b18f1a1d5a07ac66d060903c67c490a507f63dda048c713010500a641f9524804f0c5418d8a508043085442e401980520d7400c83630042009c82c846508ce5144010802720920d2482d40278042009c00c81d5012203d48ef828301e21f1c06e8fb481e3024401081b101ea477c14189f103aa23cc078896d06c60d74233813908ca18a42a5802906c232944c682cb23fe25ec15593130f2a1dfc1718309121903d60d880f500420d741b1815908cd03d604880f5050225b207ac203064e196c048802106ba0d8c23282810c52243418b887912b20ca44f489f301ea160441886888653152c29c8653012200847c289df133a02440ea88f31136084c0d58203084226d44e284e708ed0c9e048828113d9024610181d5036200842a5853906ba0d8c24a809111ee1194233813902b229443298f8513c654443a0878510f225742a5802912224804193897f02ea524c17f432786124de2048c1d5036200842a5802906ba0d841b1809101e2233c46d887911ae48041b588df05920c241198ff91fd23fd47fb91dd1fe10246101849300420d741b1809105061194233862902720c9c4d5809100420d8c1ae84650c52119c09c832709c606ac70886a510060a0c10a81d5004e00648cf89f71142108406f89bf1efa2732193c4e3042a1bc4a52428380424042048c1d500420c9c14180910de2190ca69834a864f0084a6c40918506190c048428381e206c2048c203036200841ae836106c6119c09c8091194a4ae426982830fda069c34b84ef23fe25bc4ca8981055605bc3328915064e0c2439d87948123085410189e728fa02fc04889b2850704e4314836106c6329495c84d30fda069c34b91ff1c221cf43a2879110b61afc4b7899524122602101c1d5036200841ae836106c623ac23284670c5204e40ac89670502274c10a82030c86276c27786f1294a273c65289870fda4b3c8ff82ab12ed080e0ea88eb03620a044e9821506c600841ae846702b204e4232854b0a72276432986f51f0a273c0d58eaa83ab06c4010835d06c642820d8c02103aa06c48ef89d2836300840d8906304060a0601091de836300840d882030a12416a0d8c0211f62152c29c854706ba15041b191df1186) (ReplayFast.packedGroup 6 0x8c46ff4563907650ea104c72b0ac61464104858b0f251cae2b185190412162c66683450ee1162e2b1851904121dcc63945638e560d142c583490ac5162e1a482090a36162c111879690e30a945aa481780864f74047479798121384600472b8f2e08243b88b45068e1cac1118b2c8f2f146c10484e318e2071439d83470e56088c6004793868e33323b9c22318051dc610485190a361d1c6a08d3509d22dea3a3c73b170213845bc473b89c613bc69d45638412146428d856319a51cae10485190a3651ba2c5cc7109c231e2104cd790a32146c28f85f304120f9c1fb85ff000e1cac21483a307720f1c7498da304be015400383d50b16206441087ad0e2e11b431c873b1d4d1d06029805510c11cee22c823c8e0300449ee466f80aa19ba374c6070c123a0ca228e4a84131ba437182090b761c04385872b87fa0fdc73f470b80964c12380c40307ee3742104c5350a7a146c28f945d230e0fa4385801300360ddc8cc83a30412100c6e68de11baa0f14042800684131c2c23184dd041207b410685190a3a100c6e68db71baa4d7c239819f1b061c046d7470b87fa100c6e447019b1a357236ec25d04b6521a2f5c6e50bd6179c350c63d0d2109360d5851301de442c126464980864a5a31ec6490c7a153a337c473031e047425487df0f5a1f4c9c540ff81f603fc454465b8cde05ec2454563a9aa33342728ce085230a4436992668a9b0324970453b9ed60b5c7a8426785c23eaa00fc66b0d21003e3a380dd11fa003c00f853b043e005c21083772b0a023c4818f450766099a2a0d25702a6074223ac6f70bf10a0e07688d6850313b423a4133888a122a007c5410266003c43a8199050624d44c588f101920a0419f821324da27744f7872503561cec23cc6a503a50a0e007854102660a0c46888e1067e23e42e588e48507086c0cc84790a9a032493687230e4a1ca43e486a5100e4b442b189851326262499183cf050613b44c142838d4e33cc0d382828ac70a0419f89e48a9b2484140893288f306ac2a68921067e0cec4a184791231153610d81990192437493645418266003c43a887111322214140889503560cfc19d889f10fe11e6378926b05c23ada099c13308f111ee1328797261911e60078875033221c4446889910ee08540d482652ac649dc1e787750ee220243e792b50f26339493386cb0d2e1a84293889509ba11ec2698445112104ce0078875033204cc4e1893511e2099410980c924ee49349364133801e04cc06e8906826704cc0d6c0dd11f904ce0cc82651f2e03243a0400f90ea066419e8349001e227c4a18993139627bc1328f97019a26f2007c345067a21d40cc8221043a150400789c3126a262c4b5826524ee1dc43c994a3055625e409987010e262744460849d13d5003e19e81c5001e0374480400f801e24b42e589ac801f1a6c378851103320d44110821d0bba003c3ba881724ee09940d6892f0266247c42c88fc835b153429d85490a86196c33288931281003e0cc85dd0d361bc410d851101da0d44404872b0f9e36ec293928d22ee4c8c67284eb005e01541d6800f035a11e441e87770e1506b68ae838b0ac64d5a007c359013e06643db87b10e42003c3de80d9035a4d943cb92668a8306641a88221043a223444c8877110a21fc28b85dd0de21a6c13292770eea1dc43b987cf0f261b7467294a30556220c09985408e1723d40cc932319ca49dc91d93650f861c2c06e901291eb4c8c6729277247621641d693650f861eec38c87af275a125c8ae4875a2ce23d40cc887501da0374466890711fa084c064810f0e46460c93b8265067e240243ac0dd10e923d606e88f511f923de1d28f7e91eb037448985cb120923ce0378ef891df16542c8854e91db1bdc92848eb819645e2474c4eb233d239e45281ec91c708c48b9856d2abd237ea8392c491bb03fc01548db888a4b6427f94c691b3019c19448d7843647b2337c48923c219bc16448d58162233e02580e088870474221463980624fa22b7c56f2ad9006600c86388b2700642c9412b803204aa465c0192ba1232600c95ca8d57006435548c780325712462c0192b8d06ce00c81b281cf006407348c3803255da45fc01919d122ee00c958691730064a8e48b18032554a457c0192a0922b600c8eae91570064992414980320522454c01925b9229e00c91ce914b006494c4869803221a2451c01923ed228600c90d291370064868489780324352015c0190055153e00c854e911750dc11182af14a1132631184c9089d222600c91090b6e57423cac03d0e891d2e1fd8401200103764458795003e087400b888910ee037449f88a1114a022c187889681bb1e5443b889b068a2344012801701ba2224445821d06221d2c79d48a18f2a21dc44d819905160d144688213067624840d48347128603b4153888906a22284497851502de1c343a688010ee62164496842325a224d2450c66b1e0e0bac348489d8cd6192c348489b91121e5448c83091116088410e8fe905aa0aac16b8f9912423ff4140833d067e24cc468894308c213a47fc489780ea3bba3e0c53b0a861f02449c713123d223e1298fc49117066411988898f2a088410e891f026624bc8fa8301114a127449f47958f2a22240cc8025043e005c19d83450e0203744458233110625c446e82650192093c7a1488b804a)) (q (ReplayFast.packedGroup 6 0x162c6d9419f814636cc0638da70c0e067a063c3a3041a146428e86e7034626a4327869281471b9c0ce80c70d2208340d1825b01ca082400085190a3a065c13889a92746028c747845f1c1e3bec47140a3833a096c07293a30412000498d860f00161d0402a934b000e0ab4051845f1bf5031e104800108a6067412d803301ca09c447e845d2746039474180c71bee1c5439a920a818f031c06882ac90770ed447046fb8eae1bfc9df464f87461bea0cfcd9b008221fa050c629033e162c6cd804106da1e9c41687a10ef21eac6ba8d8908d610cc42f860911f221fc050864e8b170394104800108be11446c48da7007a181c08e883b088211cc6cf927b0146001c1ea867f0b1649d241dc0e50412000428c851b0fba1f4c39c883f223a50bca92419f8412000410685190a3a1b9c1d1883b1b36117c0cf89a90df61a3241dc365074a20ea15ec613057923fe0d58eb6913314dc2cd4883806649d234ec0e50a32147465f849719810abe24a8a5084e3146428f83a3076e4dbc003419d841a146428e86e71b2e0abc09c819d04e20e8c4d483ad0d26220c7324271841a0abc09c819d1b2e0824000851d04e2226468984530d3a2bcc7358883289d09c61578d971a2609c2470c25f274509c601980e511c2398413887150e6a23fc9de8e6a91ff0824228800084e300cc1389133275a097c471c3c5000d23860728209000248747358453288a39dc47c8e44855f0abc6f9460f80660944307469d81ca001caaf869d1c990abe10681a30412000422a8e6b1b2e00cc07285190a3a146c230845f113239dc73083a30c0e48546bd82af0d6e057428648998a32147437388958d2226a243fc0e51b3648546d9437b81ca146428e851f19aa0dec66d485f8a3a146c6c98ef71b4d20ee1d1883b000e220c6cf83b31cf51cf6019873d06d920ee1d183b110fd1cf68c582708dc70a24200932c8d3b456413843ef84121174000434188c23622138c03300a6094404140e58d3a09c473b82e11be6082400082cf0dce1cf4722820d0dc60c14961832103d2117c730851b0a3a3bdc7358e1507de38bc1a086070a3e0a148988dc50092379c07281a31cd24e2499085651cc91b8e34e823122660d041f78e2f041200041388e7705c237cc39e8e4502520884167820d0dce1b8c19086911076117c0d185ad1cc201944708041074a1d9c1b646e3841200040f4856d0dc61b9c9958537054a1a448f946e3841a330c12481a3103d0fbe34e82711cee0b846f9873d1c8a0b3c10686e706564b0c99583050a8a217a1a0c3410d3a09c473b851b0412000428c82e11c6637ca1a0c69d04e239dc00383d50a36147439e8e451dee39ac303835b0a3e1adc17080eb1b8a348c8c3862f1cd2470441f42718d3a1cf472282cf04120004106851d0dce146c28f861d04e2001caaf8231060a0b1c1648023003a1b1c19582531c5e0d0429985350aaa0e841f78e611cca39a41f98285074e4cb21a0c6e70d262dca138c69d0e7a391416782090002154413886c716e509c634e851b0a3a1cf47228ef71cd623f46f9820d03420474167820900021b8c373851f08ba4c54730803f06824e247328473074a0db43d090eb0f5a1f4c43a84411c2a14bc29688e30716330c004828b04e2515c1e593cc84e30c8419582711c5d0d0610480010a32146c6cb8d1307660d040e2850c8e7b0b5439e485b8756225239ec69d0e7a37ca40fc01125611cf616b82090002118473b869d8e7a23f410480010e7a114c40f869d049e0b6c28e851f1132480c70184731bf5207e39e86290d3a0c541048001041a146428e851b103e06843638b1516262c6434c86f10d7e216c4048dbb140d207e47e873d8d3a0c5c184820d0a321474373851b0a3e0b4447f81390d22207c4818d4b1ab635846788b8d060a5444118873d23061e4491d916b195233f4152833f191629cc6b28cbd1acd240e47f869d0412000422a82dd049e3afc2398b0e903f08240f480008d3b240c47f89050412000440f82dd1c562c3c22f8e8f00820e941b688670f561c640688db3050a1a74721490585a20b7472d490385b6147428f86e7041a240c182920304120004229890508c211747018dfb1bee11cc1d28c1710ce172c5ff490584121b1c0004903903e557c104800108a6083428e851f11fa068444c920324720b6c7018dfb1b1211cc0cb8aa291330b6c6f1481f859e0824000820d0dce08c4182881f11fe114c16d82d1047a380c6f6861d0592117400e8df7113201046fd83a5277221d2480c287239523fe16d82dd1c1d207e373820d04620c1447e82d1103e0b3c16e8e5b25860cac72182850412000422f8e8f10ce0e8c1d288831d45207e373820d04620c1447e82d10412000422a8139059e001c075868705ba378475f8e5b0252379c1648185034650c429f8e8f28e60ec42ed8ea3103e473247ec20908c2000247dc2e51bcd23e616c920e91eb00cc12d858491e30a140a348e18ada0114124802b0516025c13848998a3a147c44c489f832200fc9fd879e913315ac1d0489588e621d49c39342912701140af48918ada1672446c3d5283d221629e8cc29107147428f95cc90ff0eac28e851f1cf60edc7728d9a90ef1384598487588e6457241dc5190a3a1e4e44587688ee70b5ca9347718a3a146c7278ef71d4d1cae33d811e8b17) (q (ReplayFast.packedGroup 6 0x1ab447749b980920692376c6f50dda35c234ec5510d861a724dbc0b10839187e327861f08d526d6009837693671b9434849b1963e44ba4d7c56b2b0126060f3820d130126b6356833893571b7c4d5495992b21baa4cdc5b7133526ae2dd8968935304b449246b38d6651b24d2c043287e19224d1c55f0aba3fca4cfc98d0bf5177e2ef88cb23a1060e00d81828e6b077c3468735002203824cec13d10b9266e199827a933320c41f6499781922d7a4cac001073d264e452824493231b140f3498d8dbe0cbc1814983930654ec1da950e9317078c8de4989a796530a4c3c3250495261610a82131451260e7b68f75075e3b5232dd1610cb52606356854e92ff2e1c339854e92fb13bc5ab410b83f2042a47bc8f71eda0eac7ba48f7876223da4bdc3910af125e62b7918892ef09fc29e895c92eb1a1c7c84973a37e06447664971a37e3b4a4b7c67f1ed125b679583f31e5d25ae2b7839c92d319d4338854e92cf0a2c0cc82730662226c0e34965918a13624b1c28b033217b42f488cb293925862da81e692bf18f4176495d8a8a19e24adc3b707563b5a0c1c0230305256619881c692af3b4c7af83a91ec12446037891092ab033c0668a1492a754f47b4468f8dbe1a3a0f0c1e1038d25462f993be929f060c0e3494d825224924a5c1b3038d05e6094802a81eb515c163817901e9252644d81a0928f115c24549459dce29424a1c6ab09a5250601b87370e3e4cfa49fc11d241611cc53d872e81eb03d418285690b3124f601e8ee8927724ec7e084511f8524ee22f8459211520ae3fd882a9273225c245465180721942499d599094d24c63f184a6925f19aca5a492d851216ac11b41939196064a0ebc5ab03ad24ae4658690924f02e405a858a924b14641644921850a0a247a346b589a21ad248fc6a7038524668ad92551ded245ea588c6918c2125463241b9837a06e401549158d22199c1644911890e4a52486c04911cf066c34688e701be24260ec83da920f4b2496849059882127c61b490382ea071a47ec14b02aa03f247cc3e10d5e570c20e48f38656456a473c00f0d1a01240a480de91c713ec8ef48e181fa0a8a45ec2951d1522960368069038d225602a8261075e06340188082911b018c03083d4896b0fc425a4127808a049a444c0b7038d21fe336868e90c321046338c5d0b8a31aa42fc2e127e121066868d090b96349a000c00111e5208e00092968c930004324456f800215ba407c00111cd1dc600088888e8f000499441278002049a3a0c001101d1cd60008e468e2b0004763470980021c22375c00110451ba60008b0c8dcf000445e469d800255aa346c00129c9187e000861e8c9f0004abc460f800249122fdc0012b11162e000911e8a3f000475d451d8002476228dc0010bf514660009278825f00040974409800222921f7c00125110f6e00091d48543000415043d5800244f2192c00122e508f6000911a841f0004884420d800245a2104c00122410496000812483cf000437541c78002083a0cec0010c3e4e820c9c8c30d21046600081d9024d03ae00088f30739039600085b31111031e5ca8746814704640e3814481431874a084001818e0002003c5ff25d1000610680a101460e941048001000e03940758455047a2a243d186ff041200049db819281d70394051820d074a0d94104800101c6079c0ce846a81cb0834050847304120004072823d01d611546ea40e5814608340508473000e2a243d3882d064a028c1068a890f561d7c0729146833b001c0ce955e864b08240008dd508a651146f0937d1b81064e051803f07aa039410480010a32146c6bc850d0be607142c3849d0325083605180c7000e0ec4430819d8146039412993a2818f147c19240a181460e940ce83650142146428e83db041a031c00383ef0ed2094c020836d081229e43d391f108d63acc416823d08664df43b843ef8a3e146c10683e90036004c04580a0818f147428c83db041a031c4d4420d833a0f6c1f7820d0342028c1d280e50a3a031c0ac8cbe87df061400383ef047a03ac30786870b15183e7348b8f1b89162e07294b887df028c1ea83a501ca2a248f48d770f410f6e05183a50142039428e86e70d221a4c1e5864b197d0d06032925e833f08ccab0419d8a3214740ce8341272a067c072851d19910d060ce80e50a3a0d040cf8cc88683039428e834119910dee1e5869286830284373864b270a1a320cfc20d266506761f980a3833a028a042c3ab0cfe11cc0428d32833b028428c851f2719028e05180a101ca1474373851f033a0e8c7728e7b033e0dec24f869114a1067e0ce83a30146067a156c3a3023d067e10685190a3a1b9c34893331351067605185190a3a1b9c0ce819f112909c629f85370b39067e0518e8f033e1a0c730419f8146039410686e70d224ccc528419d81420f2c00380a31d1e19fc37480e50c66210437f94411119028e05182090002083423081a081470fbc73085190a3a028c4d480c7000e557c12b8768818f0f2c05040a38c960fbc104800108a63a0c05080e50a321474373851f07b6294434993891cf611cc56a8cdb09420f2c34e40a18412000405180a104e2366a050c0a3033a08240008365018e36cc341819f08aa0282063c0410146067406380e5041200042298da706da1eac39c920b068109c622e80a3018e) (ReplayFast.packedGroup 6 0x339a722c4a11c5f190c21b4bb58aa2083c5da8f089c1f2aa42e386431559380e03d8f05001e380c4ed8a9d0cd60c2c3498bd50aa2090a701cf05198a003c7828e03152a190c55685ff2601380e3458551093612841858c1117ba090e31d817b070244bca238243114e515c4c0859c998b33146cdcaa7092621cc5514cc589420c2c3cd8bdc98c30e041229443048e05fcac0407b80f6548c42a89458446251256ecd9b004e2b1418b8ab0948731845fc407b9c064174364807b1c8a391c56e8a43159e331403a8e2e95bb560c78c8f150d7a383c56e407b82763c6478a86bd18d62ecc03d8ac69c8f088c722ce45003e276a722d05d0d9239145538493003e2a8a722c4a11452308c03b8e2e9c87007c65f4e338942338c64dc5c719cd01ee250807b193638be78c86bd1e2938ae2b5859c9c2b2a741858bd49c0726cc82e8e031e0a1a442fd866b195a3846708945515a9384624d830f1961383e2508ce69c0726cc82e86910bf619ac57189db1c064bdc5534e0389360c2c5ed4ae3862a0c2456f8ae309262b926fdc5fb1bf637fe6ff831506122aca6ffca9506162e7a5efcbdf06164c0a5efcbdf0b8e2f8a6fdcab1173a37de1878c34995b32b4567830f178537ce09882ca984f51a46134ae9804e0c5c5744ded8bfe1a526f3c46b098e11ba267c4cf08d1378e1448f749bab37541cf422984a608a26f0c3c908d52b2e588923b1595376629e91d70a7137568d2856e9ba317bca7541e383c6071a6e6c6c30a39372634a84572bad37160ef81c693571b944d54d898a6648625dfca511b1229445df8313153137069f7830f18a536ee16d896c8f8f2f345538c1f18462ccc60c86ef04221f1a6c4c31b1b1131865e18319153930f66308c3d29162b1261ec499094a2af261bcc37093230f26dbcba318d216046334db39f8a0b5481f4daf8c9a1b0c455897e92db25b41fd84011f95369e24b8c889b4729344ff8497149133766718adb092e3372660c5b107cd32fe6608acf092e32fa6b0d2f9026304c409681c68aff3584a8f8c050afe301a574c30915d1367e013830b17c1366e5d894491529258683a8fc510be42522d8c5b112c10d76a0b835c9b2f17ec4c34d93aa66300a6c6cc39174a0c5455c4d8986222b323e3c13d0f8d31866308ab7093a31a26c1cd8320ea0e9483f4d8387560ec48364d71808235c26bdc05f1e7135e6209938f268135dea738e0703cd19d633a8cc29aeb14f429a859c9ae300e401e8f2a9adf31dc55c849d18dd26ee4dd9436913314fc44c4d679ede10b26b2cb37184230a48af8bea9ac32fbc68585811a1135768d283249ab7084c4e0444f88de11ac27c844e9097212c64e4d5598ea2e942c08c768e5f35bc397470790a21c1c9b2462b8c560db26a5cc41187a125c558488d80362232441c25f110523d616e88f481a30eb40684d3ba99e4f4a645c57321f9028e01b80a28e7713b439d4a3189e2439a480c03b120123e63128c8a8ddb1bcc37645e78bce23e246cc3bd11b10f0e1e195c882f705ec51841f380de07ca691c57503cd344e3799240846f0a2411b4d0d86b2476a67fc67728e12e365c68bb08c4f44bc121862699fb004c8ca4cf998ee31cc24a8c6e937f003c4df4cf3816602dc2c54cab86162f5a4cec21113391f1641884ff08b6134a202c7c50809228618194c11141271e4e3821d05fd269e1f383e90a7a268600d8248918335b46aa8cab250a33fa45fd4c1117d22ce2638ef68d43269c4d088c1093e22ca2c9c58f0b261a82678c0c714f106f601181bd227533a65e28c0917ae2f940b58c0699ab1004786414b8296068265ecbdd18462f34610816b17d126fe45189be8e7f2dfc6a2873f19f132a62a381772712068a4bfc97f03cd322e19782c6990f02e41f44c31914a09225facf0318812f2e5e58bf518622b02638c6a703cd30c65fa849b190d2fd65e5849309422af20aac155029600aa5f9c4f907cd2f2e55b8c65092e31825e3c6a3122d2f06481912323e92ed630e88a2972b463c7864b8f952a2e362518bac970f30cc91d8c8296e73dac201909290ab2154a8692f4963f0c9412342af98820abc61e4b198a7a151433c820c93c331cc6188bad189e31fc4f08c8e931746144c54b158a020fa2589cab918de125c63945df8bc2177a587cff104b23c3243dc205017a2282069c03b01a621ea586c4df09da2cc2513c4eb144d2bce12f909095274e9c1164a7b982e2ab424b8c22929f0f6c4a74a799832139c5994a738d463c7a513c4f1166528565e28bc1178e2f345da898f179527de68189f71a1526ee0bd89ba92f751ac2a7867312f5281e7f8825320e927e612e824f201927de24a8d0693eb0494097846a93e70a141448f4c93e34a6c2c349b9937222e24f7c89b005604940d049ed93b227ae12d8ed093d30a244b849e793ca09441448f3a93cb0a2476949e394a22b442518ccc93c30f440cf49df8aaa0dda4eec27903061baa4edcbf5153a125c5f949d985120a147a149b584f609e429a89b493ab05dc33c49cd933615bc4e649d3a9122fba4e6c9cd066203aa4e8c2891305273e2b48678939b09ec13c853d29ad272e9df90ed20252726739841c938f25a418149c592d247f24b9c20b034125c64b98970938702dc9fc4487890e079a4dfc5bb0a9d26f628e859c9377112424546ad8d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16442ca86ad0d562fb446f8c1c91d3171c53d48cf919e1f1a458c5c718451f1e2a4807b0b2e03d43e388099552172454f47c780f61a4407a866b0a92165c6c987c7092e172460947c78b2e172460f4713892e171c609470794f6171c60f42f785ee2eba2a4c0f500f6165c5d780db0cd64c5417bcbb30b8a2e92121c61d114d03d603d80f504861a547798549219e0f346e48b130c860c0497f92ed092e0bdc2e28c8c8a931e6c121c0f50a92090c6ff8df71561090e2a482430c5201ec2cb859501ea1c4c2a58d4b0c76190c18a894d1581152607a807b1012090c4ed85490b221f1c0d68597054e164446580e50a72082c1df956e8a931a2c31485910b2e16542bd863b0c8622c42a485b101ca1c1c5618ab3158e27f410d876f11d22abc453820e8e0f165c2bd849705ee31346468a3700ea1dbc77a8f110b8a1c1c1e284e124d63c3448091a893b7090c467c8cf00f526c67cc82511dc1233e2cb86431a792026121868b0c5201ec2c885970b2a03d4389854b0c76190c46580e50b4a16c44678809129b2b1c4fe821b11d223ee10788a7054d23a62cb8ac30b22165434b86ab157e13848db93109013165c1d18497146e01d477a8f11054e02a41e2828b1011233e2cb8d3c901309b4786876b0f524452121c07b0b2e03d482e89b30d2237ec2fd866b1a96189c1218349162620244678ac315662af453f821509da467c402878529ba0cfc55a47898e8e08cc1558fe88487165c40488cf15862acc5638abd13fa094410d930f04861e22467c49700ea28da404cac10fd701d451c46279e320b5c1708efd129a3b8221bd5371e310bde6d38c96848720244748ab881eb01ec07a82f700f6090c8dc879b0d2619a477990cf130e091c1e6801b052a233c4f542438486190c11182f70486189c21b830f196a190c2e38cb68c4f088c1218e2f0486190c17b8191032e088c03d82430a96337438985950fd61b84784861d11de229c2d98ed1224623ec313824f1db51fae2a587130b22165410786ab0326039476880bf1b46326c24b91a919b2138466f4627914a497a121c2f720ba26cc34885fb0cd6189c66e8243061e32cc24b8cb08c4f17ec184831515ca2b9c31383491506280462284ed15c1189e18485fb062a2b9c2e38aea85ef01ec07a82f70c86088c21b82f70c86189c24b82230fd63bcc43982a714920a5403a951a8fd70bdc111807b0fd6251667585cb199d1fae06e85910b2a171c0c980e52a3601d4529462785ee088c723454b8b2a152ca238381225e26c488c862728ae17a4356820e85ef088c03d905d13661a542cb86910bf619543358cdd0fd62b645668ad502de10dc1a48a8113fe032449182f70462038c13449238f12202491484dd0d911fae34a85970d2219ac66e87eb092e171c66f834912462d623f5c66b0fd60d245ae89239b4601d406480e31da51fae64d8cdc8f8f433ca3b956e81eb165c180407b81ea215407a807b175a2a542508ba280f703d45e5866b2ba603d45e5866b00f61a443238453041a575c7158ef281eb03d4a9180f512891b0656d82438b922b4207ac0f504863a5c7088f05048603d474b8e11198903d612186c101ea1e6a360ccad1c2a0c2418a8ade81eb090c07a905d13661a442fd866b195a2b8c4ed40f5848601ec36080f513b62a74185947f17a903d612180f500f51b06656947f197d03d6007862909ba0c2418a8adf15ee280c07a821b176a1a5c3608afd0b1f1bc495d42438b1e090c3e3905d13661fac553849311462a8a3f5c4a10936228c60847c78486163c3e38d9b0942126c4398c108487163c121905d13661a543f5822315b2392c451c66b03cd1fae250849b0446336c33593150a3638ca121c58f00f61f1c77982230fd62b641218e4a8fd7128424d824319b5163e2c789db0cd61a442c789db0cd61fac349458f8b1e088c721458f80f61fac7798223197e090e229820c80f701ec1218854896b290c0138afb062e2b3a121c07b128a548a106d119219e1224245857528ed01ee4f284b500f608344f28c651246090c2a88b1f0b1e04ec78a863b0c86228c635820f09c21aac6314b1f80f61a2c2a8820d13ca2e8c63282430b3a15b42b58bcb25d6190c6318c6b09c23c541288ff893cb27941068b1f10e6276a58fc9e5041a088c4398cbe93cb0834121807b0fd717fc2a8859d0ada279428e8b1f05120a1412882690fd63f9258fd51b05121fac76949e597ee190c2e38bfa841b279410684b590e62f2a106c9e5048601ec3458b1f0be6163c007813b1e2a2f2c5fa88cb02f6169410680e50b62515c77a8f111dfa0fdc16a85cf1dc22094231845b21e23c3425a8f12963f01ec2a889e5048616742b6856b163e2f2caeb84571c072e541d983a51e1d2c7e5d684a11529279603d82430f8e191c4f283b7076641d48838af985123da24f2cf1707623c3488389e48f8f1f1c2ff82231c891f1e2ff855119da1674107856b0d1618a4707849b0942304432192eb0f8e0cf48d243019de646e43cd82a5163d090e7018e5b0602090c5fa8315156d0c063cd8e4f1959090e72d807b1c06003c2a8868b044632b41218cbe81eb154467682710b3a2be4107856d0b8e0c0457e86a901e9396e7018e971c23393c3cd86930cd63842727c79b0d2619ac5714e4b8926128456a4e459c8a391e67185c70c86) (ReplayFast.packedGroup 6 0x1da66e08ac506222aca1b9c0cf019a283a1b8c5ef06e10c4e1898bd686e304041514195861e33ba03dc90f1162009c03d87691de61fac14f89ec80f722c403d87eb032a0dc4106837313da548c22c89310e1d0dce14a838110c90dc6458890f1de6009c4b0815d032a118ca91845f08b21fac03d8421129a548c210870f06e60dc400782630bfa0ee44bd88c71272122413a827723d6244c6b28cf10946172c4604961921e3bcc45881952a461c3c3f5807b1263003c21089e9154e27ec550821b019a03bc1b9837106ca0ee44638aa509be0f4420241958fd6243c458807b004e06544b0893105ca44ba498c90f116224c24b0c02700f622c448787eb032a25bc1c0829b0bca060433b896108de26440f1950892df1fac013807b1162243c0ca893190ca433c1e689ed2a451c9e1a38726832b0b3c7799523079a0e3c498815d032a25364ec8ed1032e25320cac70f04c64404a4491bd244208b4230875b054a03c441689130d0618dc0ca8c21145a2cdc653854c92635484167896f13b224c41a2894d868e25324b7c70f2a42098c880948912620a944894961ab9e009a4a6caa713f629f45568f93154124c60cb819127463b8a489c9fb152e2a9c55080cd1f2d243e2ff807a91bf0f3421083a09163009c3258ded00f51c9e19d83450e4d1386341868709c1219614a88648e4f1c9c445c01b03862292393c24b234a261a03dc7eb00f61c9c404802700f61c9c3f5829f13d5095612a83ad07663ffa404c24f04b60a2476747278e4e1fae01387c7868a038a3c9c5510b3516de47785b38b6616dc107478583ca038a393c02700f627644f3829f852a0cec4cd937729a20a7c0f382fd12b1191609882cc8b83070c000454b867609e2270c25b1e4511fe03a821713810d0e3d3867f126103d61428fa081cb03d4779407b81ca01ec2e040e5804e0d1c458407b804e152c404849700f617246c9866b0c8a51a203dc89d1825009e0728027068601eca1b954708fe10846be84e10d821c9c55d8ef3046208342228abf07a255841528aae8e4f086c2518075190603bc77982a5046204449268b868d8328f425189fc89c30d0c03d842108fe03940139547286e3bcc152820d070211144f0402781ca0d0c013807b0842138439386f50d8217fc77987850436088c4458ad115a60834066928d088a1ca456b880709be149a3c2c22313fd1c9e0728343004e01ec21084e10d82088c56c470792de3daa360c9fb154e1c3c550821b0dea03349468729100e172c2938aad09da237a270caab164628345848b11019a4a3439191830bfe3bcc15282311595009e1a180e5004e1b04270847f01ca01ec3c98ef3041a1c1c03a8f172a3619fcade94c51e311c1e251822314991b06270849d094611fc1a1800f01ca01ec3b4949b145210843878c0b019a03bc08787270e461e143e486c107460de41e691e106e20dcc5ee88c725fa306493e94288d8333941528bba89c30394528822301ca0d0c5168c2129361da403d84210e1e303406680ef021e1c8c3e482a5177a3e5c93e932304ca306c1e78beb088a3292013c0270ed21f1c46782a5070111fe2ff8342886f52246be43438d820d0c5618a9501ca2b142c08ac115ba01ec1d19437086e3bcc1068445157e35f426f909108a611542288960886f0394360943706862b0c54a8ac50b022b044fe8437041a10cc2228abf09c22b1c6be84df23921b4c1a4847f14fd13862e28d7c886f1b041a18a9501ca2b7403d83c5172a10dc1a48d7d01c6243a21bcab1158a2a5456e921b158e18b421b434381ca1b04425834301ca1b0456e9437171a3bcc10684450e0e128c5288c93043210cc51e807509c232841a48b51027a138c77084551e291386270931111ae20040fc87e924551c1e64c85810fd63c5a1a1c0e50d82212c36080e5068629442518c40868703943608b8d0686128c383490f880209a2383c0e50d8250dc30a88990cba2b7403d8a3d00ea0efc1538227137647841648efd0e8a3c646d7921a86871b040728c99286e01ec56e8b8d113228e403a8217138231fc1c7954d078a26ec1648c4f1afa3bf41558cd518ae3b4c8c8834301c51b0638386c101ca1c1c528890f0946338a487c0e50e0e294425188fb8b923332383c2230e0d23a61c7842c91bf0d2453e48cf919e2aac1868a9a919f0c646cf47c794a22f342518a988e0f039438347139b9a45ea383c54b0b831c3c2e485c11849152e60f85c9180503d63cd90ce81cb03d4072854b10e6036a2a5c54b01ea01ec07286950c8621e453d85cb1b25152e07286950c86039407a887314f64c04072887301ea29ec38980e510e603d438345498532537a072c54900f6165c07a80e5179a2a645e78497179219ac98a88ce81cb03942a4807b0b2e03d42a5864320ba26cc34885fb0cd61f1c404454b81ca152403d859701ea237c981859711f6125c5ef854b11d2304a47dc597116322c460f48dfa0ba26cc34885fb0cd629ec98087c786162f7424b8bda81cb152403d859701ea1f1c0728bcf0c86233e2e38bd281cb1f1c321807b0b2e03d40728aa90a92171c55640e58f8e190c46784970f8e152403d85910b2e03d446f890f1826232c0bd80e513b2377414291ba91bf1f1c03d85950b2e18a42a4859101ea23a42a585c712262f8c31d88cb01ca546c0c788fb1226)) (q (ReplayFast.packedGroup 6 0x477c15289cd053e26d422f845d06760cac4f485390cf212d41ee8a5109c22a6233cc6c107ba27fc33c8a988d83280c54e8679819a1cf229ccaf107ba2b4214fc3e7074214e433c89e9032e118414f80f1290e1b7416e8d3906e63b5214fc781053e3bcc5f784a5180d19e633c86dd153a0dcc4c1467995e2281454380c9130514e66c19489238a1cf45f743e7804217fc1d083e70a522764768819713da4c0a068c03506da1eac38c825b01a10f9e01085290bfe0f9c1538295074214e230ac6830cc114e64048c2687cf008429485ff054e0e8414a89e7184d0e8601081cda782477a06ecef3052a27b2013cbdd18420c345e64021804e499401082a70a72037434a8643004e14e406e8641244646bc8b691b90a3e0a8c46f81a481bb008406e8027034a04e40e68bad17622ebc59486f5174a13b42e287cb176606a419f8ba0839b073401381a302e61a8c8b681a50042488c06e8139001e0a9c1d0834701c6276413483e710621b046108b37184a210460d43e78d8622ac4c382a28743008406e8c26839b009c35180dd039a2eb45d8849517510736013821f07ce1a8c8b68021244603740e681a4864719e446041cd84c604e4153842d11be0d1c19f91d31ede0e846108b3717c228b45288beb043603240d482ab064607321d0c1391e3e09a41dc87c5074222e430a48df82b2055c4b3834a917312544bd47c58d4e1f123bfc3b50dc51b064a68615861a2f721f3c0af1371008601381a502a600842f18539004e06948d7861507ce1a548dc85fb219a0ce4175864306950f9e1f380dd14e6009a30ac021004e0f9c2f19223054a23040d18e8b08fb244420e43e7884200860108539004e1a4c33586690d2a06940d1817307ce10a2202c27706950f9e23188de8043009c0d2815300410e86a448bff180e1254601402181ba009c01085fd14e6037429c88b9004e45b435181a3034a003c8d783a1079a0d9402688af079e0f9c5d68a1d174e2ca45d2821b01de032c276840487cf003c02688af08fa16c41f3447d82b226a422f84630dbe11f48f5833919790e860b9800f03e60e8429e83e782b20f9a010c2a50bfa10a401381a31336079c0f98263034a1a8c8b688b90a72037409c91af079a118c0ac845908be135c8f5877f08fa2ecc5d88b29173a00845d5447d88c604e40ac845908be26a426b91eb08fa031c49d907d212602148484307a4460a9c2f781a3060e0a8a2b3ced1075a248229cc6c10bfe18540139223001e0a9c8b681a302e655f429c82a31366159c46549958ad610724bdcc13165e21046074771843e1dc23bfcbbb1806302c3bf8c188d8317fc21880270bfe068c30a82a7052a087c36081a492df1b7c33389be92c316b411b41bd82b2054c0de88a892af2ec45cf830d1739253624a830d17b518562ff861512630a9c2f7842c8c2b1854013916d034605ccabe85ff2446394a1f3c157115e0f9c8b28c71069523064cd81e68c2b17fc01381a5034605cc15385a1077e185446088a8921f2fe45ea830d178511f623e8269121e301c489c30d17ad243e0668cf11eb109a65e48a51092a2f3206ec0dd004e46bc8b682692372147c77948e98ad6265212ace0304aa0b44abf48418dee23fa3a5c84110120a244ab442f93661544676426984d23a5a06ec0dd0e9609a401391af22da068c0b9871311d221948678993178e27b44dc80b11ede10ba474cef30e9709a408f473d8e7a3b4a121c2431365189e127825b0e963b3a134c027034605cc13486270c8246e46cb8ef28d8316442ca85ec8c4f09a401381a302e645b4abe8597054e16542c880dd034606942f6c1730416064c45485e9055f09d41514269804e068c0b986a322da06948d786c102b2054c157885504d23bcc89594771326118c22f85ed01c6189c5798cf908061cf612f8f6884d30f1401381a50d461b040ac916d055e21540d181732afa06b445485ff074606145ca88b904d2218c3d090eb054e0a2c1df921711823f9439e8ef4918302ec6b348b9804e06940a980e290ab0c5c1848c528d831b0401381a522da068c0b9871301ba46bc77988652256433c4c9804d117227b40588d668e270a941228ef28d8317fc36083bf004e068c0b9916d2afa0694153889902a61c4c42a842d01c620c47b7941913d9215606e81a302e606944548153041645b4a7182a30dc206f60de834a8e271c4c90d46c1aa7e009a224c5ef1ede0404ab340db93fa0c6c51e407b95860c6c64e402781b6009c70c807b004e50dc06d95471de6083422284490d8221544608727118f0ee48f048c191d20f32458cab7063631a2360c0db004e386436047eba9da0ad42008b0e8d8301ec06d8d7d0d82551ca1b8027054a0d1463080e3056a032c5a8939114fd1f1e63b831b15711b063608a3881b701ec01380db1796227442a40db878a01ec01387eb01b622745e540db8fd617fc3e3807b004e192c00f80db0c9626cc82e85fb11622b0c58985c5068e2b1a458c30f189e125c62647c78fd601ec01388b10f8e227406d48b18bfe01ec0d68027053e192c4d9905d0b2216546cb81930bf600742dd842d07c21c9a3e3c3a300f6009c1678b950f8e09a4200924e8fd717fc03d85a1286e551c3f583bf23c21da23f5c07b286e17fc2d083a32a8e009c16783bf137647843f5820d088a1c9a3f5d3f11729) (q (ReplayFast.packedGroup 6 0xbf43a0412f825e477a09dc01d111504be22e852909f2198407281f107d2006c4c340e5a10e19fc84440db825e034406d81a5004205a48ef40db81b60a9c09786a301ca0344026842b0bde04ec0c18ba3176212645d44183834a00848ef9223024a46bc48186a3009a3bcc42a851f219e10742658727186e294209dc12f034a00848ef81e9039a0394068804d02762e8c50e8ba51652032c4a9413b825e00848ef9223235e240c07280db01a23bcc28f90cf0d8a360c430412f81a2036c0728021039a0134153813b085604bc2f78183009a0344072813b025e00848ef80db0a0a0bdc03d87c6821f160c64e40e58042034420f83cd01b60a9c8ef80e50d4646bc0d292230346480c00081e903e653ac4c888df0545039601080d101b607348ef82a7083e0f34026810f0d2a46e4349887308c225e40f980e503c6287454a8ba5037b0e84594410f8042036c20f804d01ba043c56e834700f62ebc2e28bb280f701ec0dd831b0cc106ee2e28ac6821f013401080d101b6107c06e81cd079a52241e781bb0fd62ebc50e8a95174e2f4410b80ef0fa21cb48b3810e837710e490181ad888a120466040db80420134068842501b6069491191af1206477c0d1817308461a8c886923f0e2607a45d18a1d174a2ca4065898281b7013401080d1084a04ec15281cd0bfa04bc06d81838d2a46e43258dfa81b70084212804d15ba0d140c181ad01b62a542528bb0835b01346308c3c81b7013406d82b523860e0418f8dc1019629fa0c1c8b1174504be78b8f0d1da60ec466a8c5c81a30344010812f0a86008409780d10bfe10bc8ef8183034a1184348865520ba068c0b98d970d4646bc47481f71206090c13881cd009a06b42bd815929fa14a445481bd135202ec20e81bb05ee095414f41838486034401085ff025e01340c182a6853f189c12d824f1c463bc20c1d1df09f2459c2ff81f7085e09c46ba81ad053e1a4482e89f50cd619b46fd844f0e4e060c151429f8d16232c107856d0ad60a7c151424381a200842ff81f723be0a9c2158243034a0c1c0f486c08487034409780210bfe35d40e6804d035a04ec7698f0d19aa317455c83a509363c3c637856b0cd624aa0ddcc6b18c6319c62f8c490a261a6437785d7069e43ca097c11f01a30f14068410f821e032c59440d1809a06b406885970b221654153812f034a068c0dd85ec825f008429480d10b2a01340d6802104861a44461866d0cd626cc82e8597083e07348ef867b074615ec18083e71bfe37ec1a2833b025e0b941ee80f124424fc43a2878c825f26cc82e812f12da16ec0c8826313fa2b1c53f8a3115690f9e026857b004203442cb841f0602090c0e6948900421a44336866b083e477c09783dd89f236ac64383e900361c22097c6910cd6199c8ef84f91b5604ba1d0c0cb12e1090e2cb841f039a477c1538591035a15ec23086c70602090c4b6948903220b6c55883450c7a17a41ee4243a3be1b1c345841f0b2a164441a91011aee33042d8820f0172494c477863d048626b41a5430194662ae45d28c7518da31e403a82170bae03bc377923681a3008420f842511320a9c8ef81cd01a246bc0d292230346240c0f481732afa14a4180431f98ee2e941888c4a8603488c0d282a7009a06b418082a30dc206f2180d223034a1b0401040d18042197402680d10aa203741808add07320d1c18f439997e6477a18fc61501e10c068ef8bf3291103765198ab918ee2e9463a847f18d9034601091df0cba01342cd91f3297a15a428e899101a20a8c87f820b135e0c0406e8adc86030134a448d6e81a3477c19980d081bb0cec068c4f923490136010804d063e1a5429c80d1004201340d291df063e05a2068c0d107420134010831f0d2a477c3638c27063e037415340d187420134010831f0d2619ac33480d108460e644e8869523be0c04230843a863f00841f381a523be117c010852907ce00840e685ff244646bc48181a302e655f406886a311d212d20d8c31f036208b22a1c5530bfe1f046ba88c30d2214e622e91de896b1d2c61341839386071c384818328f6207a097c12f08d507de153810103ed04be097844e887727a454e429f866623048e98f6f03ed0346026802101a21a548ef81cd084a1b1c25a40d181a2008402685970a710346010804d0b2e0a9c06881cd053e27b21eec6c7041e1ab4325834a853f073414a880881a30f1420f81cd0b2e276488082952912279c29483dc809b0e8414f9223034605cc8d78903034a1a8c33c8ed113b203444f686dd0ace0ecc1cf843b1e8a150c02688ae8dbb056448740d1853e06941d086790042488c0d18173235e240c3518425054e477c22f83a313b23b448958f450546374406889208cf30e8414f8021244619e48d7890310ca069477987190f8a477c0f486dc8f8b069401091df03d213741318423054a27343e2845f13a11f165958a2317e22fbc5db88eb0f031dd493b4719853e488c01081a523be07a421286dd854e1b0629488de8cf30a7c0d2802123be07a491191af12061a8c2ff8899139e0a9c14c899111bd143e1888ae0853f0f9c1d08021053e27b476889d9032e2aac3438a9f0b962ab428483730a1d14e62948c2689c30c94618429f804214a414f83e7074212d615380dd184d0f7660485c718090a7e01084232202459c21283e70742) (ReplayFast.packedGroup 6 0x17562ea8b4c844b17cc11282c705572d1c1558a10844b2d445a782c7168e08942eac52908232d14207c5c516a5089650880ef169a2d3c37b85d508221a242bd85f9044a20dc3e7840f07f22d12344c963054d10465948b4d0dee284410d85d5233e47248ba857b12c62cea163c5e30bde0a9a155c21b058e45dc11982ab14fd08ce1198b44858f03bc2ea86e50e461f2420884a306f2125453f92bf16910aae03a8b2884671dbc5a78233136a2d4a119c76f169e0d1c34484dd09be2d2c15582a504650aae34484df16964a84163423396762ca459f856704660aac163c49516910aae59f8b3d01c6111c222931716820b1c1558d7a8edf284459485810b8a2d4c34484dd09be2d2c24a86a71692111495088db262e135c269820d167e1b9410391d30ede0a8c59d468996520d1c59e83170dea284410d8527100e20cc4008791067e26bc5a08b4f0b02344c3448495168e18a45a4849f10622d0c5a5954d258a2cfa4d7c6f5135d26d637a84eb142226be10d8527100e1ca41528b3b01da04444d6c07300411bce37986f729311bce60f86f3184126a61df943893230a247af4549a5aa1522137c5ad04dd12f601d84bd24e1262e1428f2491bf262c5998c231822111446f498b931613bc2718c17088a30724c5cb2f167211140de4983812600824c0c56b077e346a4bfc033270125f600a801d011d040e030810285ef309c17b497b950a2dc24b8c6f512e125e63e9843e92e31bdc64e496f8aa60dda2adc55b06ed25b63308d450b8e350a4b4c55f048110e621c89aa829705c40a54675851606641a980f90c7915be17f867523f9134692c92f2873f15bc1cf40b9817213449094957813e03ca4aad0bd08063e324a9d13910c525364ec825d13e524fe9fe911692570874038802a923f0a1481044d189a20fb2458d1f524ba18845e0487b91622e7236cc91f10f61b6248fccd312fa3332426c3fd2501043e087884c9223093c801410f9b6e52bc08744cd899a321a487c40107f6428a47ec8fd1eea0ff47c848fd8806100485548ef913622a40d048e9a1223f140e58f68910b47d444289c6900b20144eb48899dca4d0433991b48e9727cc76883af12411b665b184ed19cd1abe3a586d928dd09fe98b91d304fe1abc269484d976252bc5d1462f8cfe18ba402c24f20151b6644484e719c11a264028807109a20cc36c868891bf13a42778c1891bb0a147a748cf852e259a3b4c76914a117b610b85ec81ef45dc08880f7185d22e62008f328cb7478432d40f781da03dc51a48b197422ecc5cf816b176122ae5d28b9b17422e9c9428baa91331d7c11546238b36188c4bf488b8a22145428b8d488217042c9244569998615a499848898e962d7243bc69b0d3233da389ca2710ee2ce2063c713018e2dec5cc84e51721221e1239545234a348a43dc4eb09e22d7243bc4ed1845218667988a890ab082c47e81a09083230c349859103251cee38b800b01051c4e39d87128d570f046bc43918ce60e42157c5210d5503e607c82ae844313748de4179844205e241ac21324c520260ef898a849b084c12642d985b2221a21ac013086915262a481e68fd7032c5d247cb819230e23e3c0cd14251f16044808700551f06849867f21211e3609882c48e2753a43894391872212223a5c74b28dd1da6666849519911d2e26f84ed16b51d1603283288e832ccc59b8495165d1b768678f6f0db91cb650984ed14991c9e0ed83da820f30045ff8bd717ca041c5e246238c46122226dc8c509b51c6639c81408e2735042738d6c8e1330a461084ef166d1bb612f932c8dbb510c122954500d21072362d0cd22c2119a356c05d014d1aae37686f10dee35ca07dc0fb11b91aa609886e88cf32c3453c43079c6a0c1a0eec1dd038d19762af81ae866f071c19b8df28c4f35741244615836e13522f6c3512bb51736065810c8b8343dc809459b8dbe1b944bf457986e2433c7b742438486173a2b3c247064a1aa42b345698a6614f429f932b1389159e123824513260c9400d801d123d15360ed91b289b71aac26d45439baa006c00e85c08a3f28b4510830d143d12d651c80cb1699126e53280c916f511fe34186871f2910ee10d854c88730f844b4442f9a7e126469843e78b9618d2075c001038e03ac07d802a87bb02cc444431192ae2154528831118690f3609486e6820b04148e24313980e0c4c54f43a18a7a4fca1b9c3731db20ec476a437387660edc7ba431f8ed24f1a082c95502090c1e20b81c6860319a44b742fd86e62cb40648a24856b16c48b840db8b5a036a14fc0ab136d0956200825483c7078c896425580764f62121d13706d107de105887a825f04bc0f9c40107fa3d9a0f8c579130101ee03d8ae9177d078e89b85cc837b13bc43b4183876a219a06fc68d01bd04be83984031ebd036e8a8822e81a340d416b907680f7233c5df404d8c0e24fa010c0db01a2013434a85390041013603d804c81bb117c8ef404d81b600848ef845f034a037406d802123be117c0d280d1009a3bcc61e8451041903760268bb1009a2e8c2528a9480f7008421280db23be107c03d845f034901ee01081cd23be036c02680dd00f6287454a804d0042117c8b381bc80f7013406e82a7025e2b741a3807a825f034406d8ef3004207348ef873d07f604bc22e852909f219840728cc107d2)))) (q (q (ReplayFast.packedGroup 6 0x1ae461184e518051ae626f879687930f245e1465fa44602cc0814657a19a24522d9c25d140d10662ff85b30ee2106414c954e8c8b08144ac4427859e109a2a1c24b0a7e1912292c66d0f0e0ccc1958f08890f153c45380f88793121c1e48a50890f0e8c8b38bcd0942124c54c852317910f2624f916717990b4e8dc86411b2d01b614a811300d201b44ac428f8a52245a146c59b091109ce011801304e623820fbc1f713560c1208dc2d30236227a114c03305ba096c116411780ce0ef404640a7849e195a02fc3c91fde017c127904080bf029c82681171eba1b8c02f83a520ad017e114875521e2045c7ae80a7209a1d6441382890dc60e8c893905f00be4dac2099017085617cc89f4117814e413402082290eba1ea408b801100863c2c146948320bd0a36053904d008208a43ae87a906da0ed41d4906b1302415a08bc0a7209a08a43ac88270eba1ea43aa90f1260a405c14295ab20be0fcc8828367272617cc1d180a9880e10aa053c2290eb2209c3c480a71eba045c82b807f20be16ac05485f30b9e0fdc9e090688153045c82b807f20be08a43aa90eb0f12029c7ae804b260a405c8d88321015216ac1dc910721e210c4215840708324e4c1fb83df20d212cc28385052346037c2438542822f029c7ae922720d608a43aa87ad022e0a3c7dc411787923fbc114805d014e3d74913906b0eba1c5c08b8f0b075e18e208bc3c91fde08a43aa90db20260d5c0538f5d244e41ac2af87890eb2209c87887ad1cb2395c1e3828d2b62417c2d583f7220645143a986b90dde17cc2fa865f102a10ac408840706fd029e3c482290eb2209c3ae871f0eaa43c486d87ad07923fbc01c805f014e3c2c1e39337224e41ac82f807f20ae0df4145828f1f720a340e59353022d0a361e48fef20d21144146428f87923fbc22c828da0ca0eac43a40a7906e1e241148759104e1d5487890db07923fbc893905f00fe415c1be828b014e045e7459016814f395c3c482290eaa43c441b80390eba1c7c3ac8827224e417c03f9057112a41ac9ba8fb921b60f247f7837d06ae014c02f90eb281a4d4c38e80a7051a0a3c44281a90426045c292488587923fbc3d683ad19ad20de3c483b9078a415c44a906a845308a49798f5c845308a48359227209a1fcc1429017015e44d47dc8657208108a61148789209a435c41b8f5d0042010c16790412b2650fc7dc93ab226a02ac2c54837851208a23c4c8a30e160a1480b422987923fbc3f9914f045208aca779481209a3c2c167802d1eba3ee41e3890d02320232038c07113011dbe0328b16879300844428f5d0f1241ac41b8295202e01940218951011e0a141d183c9209a1dbc9274885a0821e248358837052a405c14589ad1e16019499b904d11c6485c02f808f0ed60e8cab24789a08222147858837052a405c14582850b5a453c3aa90eb10a21e24136905f1eba0024468878526163ee2468c3b5075e413403f9056910b019441b8295202e0a6c145904111c6023c4688f5d12a2221449182ec92a3410441b829b05b63ee4491c60b287e162a442d0410af61a5444248d180722342471c043008a3d747dc82db10a523461d1921700be1dac3d48369078e413244ad14f0eaa1eb40f78889093a4d3237dc25f229e0ebc37d488984be0ebc02a897e906f20dc10e88891e16330c99885330a7a271241bc8950f9e22247859331106e21fc56e904091131f3c83588371112453a41bc83711470a247ae489585da228c44a8f0b033615bc99848a3912a47c47854895859e1f3c8358e4d11131d5c37f87cf20d6097ca219057054e0ebc4a848858d0e294241bd0410f9e41ac41b8f0b0f0a3ee4ac9875d0e2e2254a219056906f330c30593310a6605d444247cf8bfe0a9a3c4c28b052a485c80b476f87e6450c058905e82330184008811907b51b5e1f690848d673efc16a90388d1f014c128897e8d1314542898d2e8bbf010c30745d5aa9244b223ec68f0d91104601c936d29dd082e105847c858f01140d042ab84260324918423393ae097440242258676070a0cfcdf30596008c081414b9112414a03ac23316a201d45a694fd16962d14594814b169e108c15285ff168e2cec1e8819f0f362cfa0a5c5d500eb089403a8a7f04662d440a58b3d14222ca416393150c8637a419f86df0cd62cfc1558b4116920c245a7892329b90b1e03a8a7f1422086c112823316a2052c4d68b530de20d2c2088b4f054a2cec07681110e52201c29384dd192a4c5c8b29255089a19b474589250d65052e19d864b02b2052c94886e90dad08ce1198b43093e2d3429494fd16a62d2c5a2849916920b1c5948423054a2d1c59d83d1033e0e0459f42c78b8a2d3a119c07514fe0b1c5a9852904650b1e03a8a7f058e1094119c23316990b1e1638b4e88ef477c363869485572ca459f8b3d06120894152833f1676159c3c48b4080eb01d45a782ab08210b1e2e28b4480eb01d45a682c716a211dc5a4887909422d0a23bc075092e2d32207c32f06950b1e03a9390855701d45a6822511a2128c24b84a116a22d245a18477114501d60c28983084a0a9c0c28075168e107c4c1407596520a945a78a11042e01d407781110e461f245e88b4507a22d2c471840e844b08942fe82c7085508964688225169e0aac2ef8b5085570b1c1128b4f084a0aac5a64225844a) (ReplayFast.packedGroup 6 0xfec1fb8f910b9621243ae8737070a17b69ed8140870b0644848414b878e20442289053070a052a0a1c11d0062063c239872f028505160a28f87080642e4487845f1fb205147c384032172243c14485ed08ba42ec2438848864f05dc34683268c4b17f4218414581c6051485183fd03d642e20a2c1451fb2118c22f8459217642e485a86bd0c8a24343128f1c8c8b116485a845f2172118c85d86451e3a05761e392cb26e6057408c46458d7a189647a9086828b038c0f590b9038a012c01e8645028a42ec2aa932708ae4d7c1dc90b51e3a42bc08e818f0c49051601e86bd05c221243aa875d0eb61eb439b882d028a05048a48637001606140c7852d094a127478e838b022e42ba322c285260a40ba312c5c108e604fc26f9433087d0f9e1708607222e1f743e9875f107e0f9c42445ed88a242d2243c75b105a1d7401e82e10c0e19645924025804a121a2f4c2070c8917061d6866e822f011c08b406980d21fc2105c6e5041503e62f480f88b77054c36043378c4a0cda2d1c25b15e5160e2e08cd68ae74cb47af45638d4e53e22adc1f9249112360a98f0682d732f424a8bdb182e05ac5f3447585fa01d43f58a1c875f09942d14225868a08921cec48d091615cc1ce4271822220e423a41838c8e165434a40a582aa4b2a040d1b90c8216ea036c08103063f440368f350dc60ebc7f180a504e23baa1d7c08103063f440368f35075e1b8a040c1831fa20ecc1d885ec80db158c0c18fd101023f8c1d88fc70d2a09743438c2500da1724433406d9f8e1a1c12e81831fa20ec42ad8c7b265a157c0368f9c8ab7060c0208fd084e3096c7e3418383060f14130c26104e1113e8b788c884e30204218426184c2060c8e38f350512154c0528eeb010222447ce916704a221ac59580cb17dd09860c18553010209847158fd484c3060c05283ad1dd5060e0408fe303063bac1308f3504e210ac1c28fd50756060c77582611e6a09c49ef81831dd6098479a8271010210c421583851faa14a42ad858308e6113c7ee45839a32340c2e28d1c8ab7414c227c45123bd0e16007804700ce156c08b841b02ee05440d980de84e3060c1388eea84c3060c7758fe3078e0a2413092f30eaa1d643d690f1104e1e1c7ea83851fc2100c1d58bee870b060c77583c71fc6157404084511fba0eac23980a9070909860c18eeb078e113a0ebc3fb013e4bcc13081d6889f060c7758fe304a61d147ce42618b560fec144841109d213420ffc7c321e21d7c412822b0b0645120c1cfc71fc6060c79a802f0512453c3aa875921e2209c3c38fd503bf09843438197105d060e7f1804b010256ac3858fdb1f520a148a7875521d6454c42840818e2e3ea42d6844f1fa207fc0c18eeb0be60a148a087f308021d5c2ff8f350dfe3f8ca7981df01011c5e2278fd103fe060c77585f30bfe3f8c1da80810dc656f479a8fd500da1bea227c77f0e2e3cd42278fa90512060c77585f301021becade8fd48e2f113c3858fa8889f060c77585f30bfe3f8c2278f3501020a1437d81df9faa077ca21444f8bfe3f8c2d681ff050e060c77585f322821bec1fd87171fa907fe3bf81831dd609847e3418384e2060c0528fe303fe01947ce825300ce3f542ae804f0be6113c79a8039046e0a240d785ad0b560a2c410444f8e0207fe13881ff1faa0ca422748219f523a2c7ed41ff83fe3cd402182710f0507fe13888210be6060c0ff8fd100fe24b47ed41ff83fe3cd40218271011d07fe41082892501060e0ff8fd1089e3f543c18401030507fe0528fe30be620dc79a83fb08063f6c7f0807f08a23f547ee847307560ca40528fe30aba013c032838b1f3a1eb4129881903fd20de3808328889f3f440528fe30be60e9c410844f29e5208605283af1fc50786058800f00865554408889b03c11c5e03f8fda83bf1dfc0718717053637140ef8eeb052a01b412f85e50be61bec7ea90cf07de20dc1768b9c8eff17fc7f1471784e2205a0f7c25f00aa00cc4bf822b03de1d5424e958a80db0a140368fa88d1f019404745ed9dd602947f14563814a0082138c271078e3f42138c3a304e2113e41087a9268d09c60528fe31f8e0974343934904e10ebe12e8fc684e30f047ea418380863cd2052c0a5266e3f42052c5ff25d20f2c138938512fa0d940528547089e10c2052c5ff25d20f2c739869081033e742b183af0efe060c7e8807f1fb60d642d583b71e6a060c7e8804b04b2157c029803304561d5486d82410eba1c5c0d78e0d01021a3c0b385ed260a02947d4418384b2060a3bfcf9d0ac60ebc019825904561d64413875521e21e1c3bf8fd08f0f0ee403f91271fb50ebe12c855f00a600cc11587550f5a01cc7ea8787075e07bc24e838a8ac7158c1448f348ac722147ce82851f521c2c7e885631f8d22161448f35050a3ea438593c11fa20ff47f0483785f23f1c40ac2d100bd0e561ca95d6902353d49b9806100c60782313c2a50c4d1e5ea5d89950b3105f60be82fe8d3f41c4839845320ed0ae634f82b9253d1e2601d8d848f0f3bac4448fd48e3b1c74948800f0342069432086952372022444d82a70d2608f433480f911951c76007871d03420694044889b0b224a44a3b8595054e18ec243471d834a25cc2c88595252248e40078087011227bc3488667090e0a9a377c3c7065118ae2ae862a8d73)) (q (ReplayFast.packedGroup 6 0x4fda038c11f04c23a3413d8ddf080201c475083a904760ca2038c27b1bbe0984746811f07761b8c427825104be3ac471480711d910eee08f826107663a3213dc2611d1a047c1d982611d1a4a2c13d43298a2e145402a83a9070d0c5e1f9959684f7047c019827b0456096c73a427b862e3b24142827b1c820044024816d00da38a40538e74862f0984746811f076a39348a782cf050a390405793c1226a3b1403683fd05aa563c02f88f31d79098608f803304c2377c913804b1d92097c18b875504f608aa18bd2271d92145c28985150f5a43c43e9940f1d4201fc75885ab2b2e0f7c1fb800d1d8a10fc2288ebc84c3047c28b851504c23b241e28553062e3a8402a83290eaa1eb41b5c3ad070d0ca608f92f304a2389c714431784c23b242ff83ba84c30a2408f8517229e1d543d690f1281e4ffc750807f1d61047e6d882611bbe0c5c746840106523b241e58093023e0dacab983c286d70f2c08f80930a2a3a842a383a51a050ca66d882611bbe0c5c746840106524bcc12e8e7486531d743d483b106cd0c5e1308ddf00720a2499b83c71d920c5c758807f1d420ca43a28e288653157428b851504a601741158b1d07190c5e99b8ec9078e09846ef851727fe1f0c3af874525e6094c7144261808609ec18b8e8d244e0f1c0ae8ec904c200f4ad88eb127823b141fb959703fe317218bc3172b623ac218bc0430a2e144c28a85ab07e60f5c3dd90f10f5e1e841b383a32ae22c5c750804f00ca0e342b28e2884f70a149828e4081a7034c1e591671d2d078e1e5843081a70ca406985b30f0e0ff40f5823281a7143c19e834501a6450c13c894d18720c2418b8c4b06d631da069c2a7026e10841d180970652143c1a285b3067a459c0e280d3036a22543da873502ea05dc3b48309062e33ba0dac27b09be1bac29e854502ea2752069c2a70a1e0d1409b83a3069206d404b83290b660cf40c285f3038a19ecaba86952372199c3348629113e4d3c13d80b30fd61c542d2803b09ba14040b080d303c6086c43b858e913f04dc1d18097038a22543da95b10c8e26fa44ac0bf129a12f2447c089010e05244a4450f865233f4287833d068a450c13c894d1b19143e8a18786832b065418d850e832b06545844329878e0ca23a7c421054d0ca646c93590652459c29a806107b643243a748899a76251462142b5a2e214f48b8895d056922164bb854890d715e46ec83ec83bb003c008801b02e607744a447878f0e16ca42dc4332a151a8e3338690858f05dc4a582c70d45211e1e58020907306ac41a483783ce1a9c660482f914a261a410c62d212920467a88f691eca3d8442d8f3a900b0a244c547f385123cca133c2670fe301b416a805e84cf0b5c13347eb8f6a21b22d9ca070b6624423dac24f04ba3cfa3c3c787080221b23c3c24f04ba100479f477f878e00822dbc21f0b6d1b8616882db1f6e3eb41d38fae8bf70b6c7e745f185ba01b22a6cc6701922dba1e6c5f10cda1dfc1e6854d262a0d2a1e6c17523fe1b841e692908a9b0dac2fd8325053a330c2a684e08eff05d41b591ff065a26340e3832500d10f364cf83cc8be305d499942198cda17c48ef4211843208445bd476587ba27ba161c01505862282267c047078e4d7c09b860f0a6a15541f68e35099d1d3e214862508391cee1f993b110a11cbe12985650ec91c5e14293e08777154c2b583bb0b391c2ea3194f28937126c63946c1852a266c2f484e081bf012c06f466f92f62a445cb8a8c8bb7176c1d892aa830f0a2402081868c6b14743494631911e3e622f6c2e52245170e26394188b83047449f458d855e149a1dec067077a023a298c4ed18e9137ea6888c08883176414942c18a7e0b0412543e7a262240448e939e87a715741d5858c85b3121c06141458fba1f4c3af883f0bda08ba0a1c02900fe3dfc0a18f3308c63e540a282d905ba3da216cc07f1efe0b642318f9508be11647c88f8d0d7a181ca92883f108e1f4c3af8441000a08ba16cc47308b23e320a2c3570052172c2e189f3028a44048e98f3f080e0cac2b2805d1eb60b5c30485310e9e20b43da82d90c61051645e89f2828700f4014807f1efe050c0a28f9505c221243ad882d090e3e342288f910d7a18dc3418f6885b30e2424c838c847301541d68388828b11742aa84571f2225549af811d08e63b640c785c109be13b421f9433027d050e1ab80290b8627cc8e98e8b06420cac14a8f5b1e7e0b542b282d91c723e5422b8f8c805305141ac85ab07e60fec0a183851eea19bc2e589f308be114422e8f331f1a3e5401e83e7023a181c243802905c20f4c31a893d1efe20fcade86f90ea608e479f466f828a0fcc1fd83851eea050c337845f1e6519be337845d1f2919be424848708a23e3232cc2e728ad191601e893d26961cec3ae402988e600a22f6c5cb2a4900a6170811d0c0e121c22088490fa6172c0144385a782050a0aec90d02b9050e0a283f702860fec3c28f90828705141fb8fdf07f63e441f990ab070a42fc2aa932708ae4d7c1d183b9217a3c84859814305b642421c2c14507ee3f7c1f990ab070a06140c78f210b470f1c0494385828a0fdc7ef838505c218a401e83f32156168c2f6822d0eb620b431b86830f8117b61e387451009168e0a283f707f63e4479085a305c200f4116875d0e6e17b21c2c2e1028a) (q (ReplayFast.packedGroup 6 0x1144038807f0b8636a41b18da08b87051402583bc87af01c428985111b3a3a6435e83631d220b84aaa8637038a0f5c42244f383d6051491380711c123b041b18ead00fe3a7411495b11b5908a628a8511031e0eb471e858e829707ac0a2922700e2144c0a582291c123ae4018818f05c21702114c1eb00e20dd43ef87d32b421914700414b83d611a40a2922700e208a475c8da5109e0f1c9af8e950a66052c9b34229828a01c4ad087d3107e08a41e38816845301c430381eb028a489c6d68d8705c24d720f5c14502ba489c03881eb09e6170cad087dd0ebe08a473845c3828a489c0ae81eb09e601c4ad087d50fc20dd628a851106e913ce0388607028a36b433f95a10fa620fc22f8ec31b5107ae0a281eb0f5a1164279458f8a2e14549d944f3828a057491380710a2a369475c934d1d2a01fc22f8ea506c63ad20f5c14502ba489c03885150a221d543ef814f1b4a3ae433f83b71c9a12bc16781852755053e22c8145829e01c42e1803503d605142e1814f006a13cc2c7804906d656ac75445c380e2051474283631cfa06b46e395ad0b1f0514237414f828a06b4038814f1b8e3a146cc83632b6239f21b1c3f70fe9053e2c7800f028a170c6d485d51c0a01041b58ea901620d8c0ec814f081117560a2803f06d656c475445c380e201040f5458f828a0104279c071035a375c0f5c3fd0baa13ca0a2c1eb01c6051225fc0b1015e1ed20f5c1eb0289124601a803f1b0d0f8e28b85150a220e9425487df0fc61eb41a1c7a7097d0786aaa81e122ce105c2144145835a01c46e381451b6a00fc1b58dcf0686376c23585c31b7a0eec6c082f31b960e94142885e877714542889459031e0ecca05436b862e1ee4a414145835a0514ad3428d874a0bcc6e54145808206b4038959f2b42051416e8dc2835b01c43dd81ad00761004acf912d0b1e1e9c3fc889f051a3a9475a86eb1d7217fc1b584f908610dae28b85131a0a34ac1d284131d290a360d680710802163c3dd828d06d60eec22a8dfc8777144c26388a11a0a104c22a83a51bf10dae01d8401225a1e9c3fc889f0f561d7c3d090eb228e0b3c16b8e5122b623cc190940d1c750a3603881ad0076100489686730f5506b614681ad00e2114422c836b1c0a1af444f87fd0ff21fec3af8829108a451c9e28773059e37944798dea86d701c431681ad051a114422c83e30776030c3aa87ad00fe3a6428b8515109e3b0499b8da900aa0daa1ddc3bb00e10f8e7548dfd0777227c1dd80c286eb19fc1db84a6851b06b43168071051a3a94ad087dd0fae1d7c3fb889f1d52117c0618dfc851b06b43dd80710a2a144403f8915092253f421483e3051a34c420183751d3201c423493750fb10dd628a85110a0223d2146c4290bce575c82986a1051a0dd449c47d9909e3b02248c5170a26145428884910d12355c6a384231ab217246424491a83201fc48884910a2601fc48880bf23be117c2459053040a2c0c504924301962a2a248c7d91c6e12449e2882b113d1f6630395a123be117c48e80390fb237c248ed5a10fba19ce3af80c28923124475a8e9508be234470084891c42063c33991d71b4924563db87b30ebe1c0c3fc95a1113e3ad4061845f1c01244628985111a3e575c6b59053094a2c6a47acb8b0b37032c53841ad8c5a39f43dd807111ea100c74289111d02170c2638e31122a1d54875940d0642166c724935b1dee478420981ac8b3701c43dd862d1cfa23d44888e8108063a1448a875b105a131c14485130a221dcc2e2859b1ad2459c5c980cb14ed166e263859a922b030c22a8df4922300e4ad08911028923d647a8e812b421f743af914712230b7472f48f591ea3a1435e84f30ffa1fe43fd875f105221148a393c50ee60b3c718890f91e6392247ac6db0a2607d410086cf0a22131c4508d351a0a108c5318d3725063002316c62d00e1238e28985150a225704698462d8a2e4ffc3df90f1104a1f8c3e1875f0e420fec2d586db03ea080436785150a220a24328914725e6437c2e7862d2506129a468c5170a2a5212464c3fb080239f2427c5150a220eac42748c1888a344244fc40309e51eee44f83a300e2145c28a87bb114e23041e283c71d3a36b402a83870f661c0c1e295a11d72114411d84031d8123064238e88914f0ee41df8e888f771eec1dc8071113e19fc1d185170a26145428884a70fbe43c43e993ff2b4239f4740841326d608ec7188403050e3a142638c7c8f7701c444f867f0746145428887bb1cf2129c3ef87d32b423a54228823b08063a623ddc67f0746145428887ba91470a248a7489f913e100411dc5150a222284210841f0476111469848a18a2e144c28a95b71a51227e1d18071007648b49fb87a10f5a225474a83bf06863ae244ac3a326d20ca475c83cb1b4921de222888a84c3145c28882610842109469680cd14d9213e33f87bb92664da23dace310f5356cc73e47359122385a375c5150a2219fc1d884a727860d9a25fc4bf070d0d0e28a851106851b8e28985111b4236a41fc95ba8c8b097c17083b7031e19122cdc5170a26144463e8423191d163e1fa919b2b21143e2cd92ea89ef452c9b4434387620d0c1b643d78ff613da1ddc75f0ff90ea61c1896a84f70e9c9b487ad0f424d1a130c5170a2210942108c7e8477144c2888d35191e17246b4411f8076) (ReplayFast.packedGroup 6 0x144422e85ff112207f46fe8da11d52387420181cb04a256bc97941fd87f60ac208ac1df029607f408a8e8904c20e8c28883d903260a248ef893487b317fc03885511122385c2b58e7911a21edc3af8e5f0512093ca7741938bfe01c42a883a30b321a2c2d88192822b07f474281df0746052c03885130a2a144420184af0e061fe427a81c5039637d422d82eb1d0210fc9f583b7075604547248d991cf21b141ec88930aee0d82257c1df0746052c28b875b0f7e4ffc73e92f304a6385c2bb83ab1cf10f660a5826103bd07f60ef83a3029607f413083d91b3204dc257841529cd12be1d181371c0e0ea473c8071095e0eac74444af8aa2083c28e859e87b30edc2ff8e888753104c03383a883fb077c0fe83a30855098673e88c9056107f60ef83a3029601c428b843103fa118427c84531bea0984740958d0fae1ef49ff8e7d082639e482983ab075a3a249c28d988563145c9ff90f1104a1f0c3af87210db607d410086cf05124bcc328928322890986289851517121a240658a6e83fb0e8c283843083bf052c0ef82b103fa0f642cd84af04c2108428485c10a261444280850b1ada17146b445c18a2614442808d348a13077c1ec81fd04c20e3c257814b0562166c74290cb0916100c4714261895e052c0fe8261085912be0a582b103be07f41ec859b0a2e144c20f84250a1212bc6a78d2b0b8a35422cdcdf50a2e144c2cd841f0b822dd469581cb09f23a122e0c5170b82140c50c45c18a2e033c0658a348b37145c288859b170a34b40658a6c8b3701c431486d503ea08043678511071e39e42cd8a6516f6072c74286c71a821afc11491108b37144427e8a1b0a07033403a44fd8a22033c25a43d983fa052c28a851107b213f45c5859b1a6113f628b8515083e2e0c69480cb14d50f660fe85170a2614541ec8503083e13f46a345038a2614542888d571116140c210858f9a62358c2e28d5e87b307f40ef82b11d0a0f6428b8515083e34a440481ec83fb0ac40a585130a2a14440fe8d151a2e340c52c80cb16d212be27e94aa83fb0ac40ef8df5029607f42578e850396100c5b344af83fa052c25784f78a2613e45b58d050196296a257c2b103be37d428985150a22347c2228e812b1a1f543f084a90322397a0fec5130a2207f428385011a3d07f60ef8e850562052c28981ed036e100c68241df8562144c28881df03fa137427b84af2956347a257c4dd219601c41dc84ae89ef459c0ef44af928e0f6626e85130a2a1444a558d5683fb0ac4038845d03be07140a58e05006e07f41ec83fb1d510f66038855526be36a403f82291d3107f614480710aaa4d7c6d481fd1d5201fc74c858f0f6e1d7c8a78ec1078a31720fed5910e364d8a0efc0710aaa052c9af81fd07720f1422b81df1b0e36746d2959b029d077e0ef822906eb567474a41df805e37e470481df1be107f6038855526be144c28a845d06ee115c00a837507b2361c7028e0103fa37ac173861d0cb20b2498b91191a2907f628b851302464fac0fe87d71bf21ef403f8dfd07f256421ecc1cb1b52567475a43758a2614445b694fd16d50ac60388461056201c40a584631d0a100c1448c5c8637011404742b180e2052c18d84630782229c6cc83d9114601c4231875521e20dd473e8413095e1f4c875936b1c6213dca06807106421fb472482b305624f542298e8089ef01c4231875521e20dd473e84130a2e1444742840323be34b2257c517148e331c0668c3a87b3145428882cf1cbe1a1c0cb8e4d2b7212ba18dc07106360f5e2318e7886370c6c1eb84f30f6e1d7c1ec44f38a2e14542c783871b32013c022915687b301c42a8831b07b236641e58e5f051253bc12785ff0e690f6618d828929de096c72f43d786363a249b487b70ebe0a24a77825d1cbd0dd628b93fe8637118c038414fa6d2163c6d6414b80e2053c6da814b08c6371a0a5c14f1b6a01c428983d71b960dd46e9814b06360ba46df8e3f268d0c6e1eb8dcb0636052c1ba8dd306ca053c6da80710a2e144c28a93470f4243c43e993eb087a10fc6df852f001a1fb436283df262e44646e784131a8d0f5e1eb87ad0f421ecc38183a5029e36d403885130a2a116c6e9843f000a0db21ebc3d7029e36d446883291b7247c46c043d7830a0f5c1f18dca87af061428a851102960dfe25487e30f4e4d1a0a5c3b10766376c6c0804102950dd60a78db508b601c218dc14f1b6a0a362308070835b184c09193d4829f053c6e381ad1b9e0c6c6eb828d0f421f4cac68dd307fa0d8e8ef88e2851b06b46e7814f1b8e00fc146431b829e371c01f807108a6374cac687030f4e0a360f58ddb26a20db41468d8083d70ec41b641ad829e371c01f836a829f01c428b845d08ae375c6e9958d0fae1ef40a7837f1b9d053e038855500fe4d7c6c082291b95052e179836b1b9d05161d384f7151101c60d6814b029e36d40a2807103d6374c2288dd706c6373c03f8dcb109e08a46ed93371b0107ae0d6814b029e36d403885130c0e445c3ee87d30ebe20fc01e82e1127a1704319831b1b85053e0d6814b028a01c40a78dd30c0e117cad08dd70fa61af441f862f26ea376a0a5c1450296114427981eb00e2213c1eb83751c0a37e41b1807f1bf90dd6038837507b21f9a1ebc071028a052c22884f3109e19fc0f585c307ae37e22e1c1450296))))) (q (q (q (ReplayFast.packedGroup 6 0x1be002806f002e03ac00780ad022a07640008148822b0014075801716c202b600b8071015602c4056890302a2433422d811508ba12fc74082ad1c91045628985150a2213548ef8d5681d7005c07581e500e20bac21a40eb80e203ac231807108b6045474082cf05d2392472f806f002e01240918613035a1f743bd82bb05e24f2c4958e16822b262400b40eb83ca005a037c00307ae01c2002c071000a116c002807108a601bc075841f000a38141fe88a081d701bc0018df91a9a001443b80031bf214542888413071e37f41f98d3080df01bc6c383b3000637e400284330a2e14540758d0f082637f408a8d0281d701bc6c383b3000a145c28988c100de361c1d980031bf200142198513082637f40758d05022b0fc412840eb888a0012037c0031bf200d600b800b808655c2002c003002e144c28a8511001638046fc803500de06140758e0907620454254800512f21f7a075c0031bf20bcc6fe804106d500d600580031bf2145428884911b0e03ac1d98e09006a0efc39584a681d7002c6c38491076204540cb8df080df0f0403394f480d715442b593e48017003c038800b0aa201bc07581970766005c02480030a26145428893470f421e9c87887d30fc6129c33d81451d2a15ac1df806b0b3226044d484db0846347a0a2c003002e145c2898515087e10f4006852f07be398c733806b1301002e03780eb032e002c73840eb8016000c0a280eb1d3a0f040a540eb828a002c1e580ea828b002c0018dad1b3a0efc075c0410006005c0a58dad1b3a01ac4c0836b1b4101ae00d806a80df002c08c83a307660514037814b1b5901be001801700e2052c6ce806f003602c405793451b42363c88c95b3219a1efc1588d9080df000c6ce856b001e005c03788a901d62d82037c56b001e01c42a880170092144c288806b13024d144d484db112e120c20d879708462c6a035c06f00d60f52075c06f003a01240ec80ea8297005c104890d0ec224249654145802e01240018e951b4a019c104800f1152023208cc5150a220dfa08ac5150a2212a401ac7e30295002e038800b05d600d2005c00b121a005a01ac00b002e012408c808a80170ec4038800b1b4a4d1c3d087d3035a04546c8400b87621454288803506da1e9c3f184a9030a20ec16793ab002d000e001800b00e205140a78eb908b638220a7c27b029d05160a78003028a39c40c883e2829f053c038800b1d0208040a780031d120eac9b48229002d000e2bd814f0016005c0ef823b1d020e941e5800303ea3a941fe81e11d6908ee0ef801707961dbc005807108a608ec13083fd04a2389401f83a527722342130c07108a60d8a11dc017029e385c46882298f621ef425f914283bf15ec0a7800b00e2077c74082019b32116c1148df483bf077c005820107fa07d41b387a10f5a08ec44a420183be002c038820109220db43d087ad065236942298da884a308040388e0108a63812100c07108c2116c75a40338066094411541f5802e02fc36d851703ea080436785111a0e34042118d0914ae33442fc41df829e0e941d68d988007145c28a83f3062e000c87883870f4251e20a7c14f00e215548838016829f0f1c038800b08c6115c70082291b49002e0ef80170a2a144400587d50f5e1f84468828d029e37d470b822904c236642549369008601940c28e89079602320a7c00b0faa1ebc00b80710aaa489c883935f0746053a146c7d50f5e077c038846311a2385c130936909e63a22130c01707460eb43b78d988017077c28b85130a2a56340d6843f087a002c296838d0f661ec43f187bd051a0eac1a1801700920eb403884631c9212fc1308d988687005c6fa92271c110a3600b85150a22129c1468df5244e38243438df0851b01c42318e49022b433408a87ec83bf145c2898515074a0a3421f800503bd0a3628b85150faa1c0c3d7834284c30ba4486811902f1077e00593b9070d052e3d3836c802f005c8ef81de802f077c27c814b002e10040ef801702961b6c28b851303ea08043678d2b0a0e108c20f84f71a6e298c1d883b3246d077e13081df0296144424d426184c2077c27e814a84c3077c2888a1b029614440ef8b7b019a12d20fec4b518e5077e0fe85130a2209840ef94ab1a69098628985110a0234d42888513029629d40668c8e83fb0ddc14681fd00e21454288846108b6098426984d50dbe081496c8d3086ef0a340fe80710a26144423082611a690ac638181ac855b43840d6428da66a01c2130c01702960fd41ff8ea883fb0a340ef80710a26144422d81fd23be0984209848909161b7c10284d71a69098614681df23be145c2888d2c83fb477c28a85111a61077e00b84010295045603885170a261454288846108b64c5c88c8d571a8e107c68a401783fa01c408a855503be0e8c231814b0a224d6422e8017034a09841568dad1d823824738818f03960b6c337834515b10ab60388463076e0eac6c38d9d00fe1b8a130c2ad0229005e08a81df074607f4038855506ee005c22e8457237209848ef853d0562250c1f0892f11150ac628985150a2221cc6ab426180e215541bb80171196230c31a41fd80e204540ef83a30a2a14440fe845712de004c00b82610d1618ec32185b1119622ec1f583950b1e0ab629c807084c30ab40ef41fd822a4cdc038855503be0e8c231814b0a26) (ReplayFast.packedGroup 6 0x12e0258fbb01ea0e8c06f80410226010c1e5817f2b563efc15390f505163e84142873a822726b477040df81ea1c041288fbd00963eec7e183fd0bfe3f142ae85f30746037c67a8631050a044c7d040f5935a205c77040eb8bfe22442ce8f990ad63ef466b840720cd037e1b387a5104e15ec2e7910527c214ac7df8fa119ea22f4318404b9f86489c0258fc511aa3efc06f932700da0fdc34a867f260a03d463b40df91aa3efc9138fc51f860f1c1dc8ee1034a3ef40b680df00da1a5433f80eb269a11c41fb86bd272a158c6a240df91aa3efc0b684570c2a135410280de82db489c7e283b91f7a15741e38ee107460d642d580eb08da4d347e084711dee115c7d5806d0cfe182412f92a481d7012c9828fa1244e3f141e38ee101d61eda002d24f0082003c1b2806504b215b41a0816d05163e8439d82f31f7e00143c943298522388a192c6c11f410c5e43a8fc084b30a74aa5417f87823ef41e38fbb07463e647e2817f0e5d085e1e38fc5042e1d14318421785124d7c2aa806d00720f1c11587550eb243c44138085a24e02147df417f88023ca41fe93c11f85021618b857b0c521a5433f807f1f7a0eac68583c71dc2015404284511f861af412f83d321ca20743d6882710364f1420391011f4102161e38ee11f7a15ec31486950cfe3f0404282170722122c463825902fe092c7cc431787f610042018fbf1f763f0c228807f1f8216f47de42f380da3eec142804104ce0aa41b787ab0f4a1c8441388f10d7a3f0c1f38293a7823ca2148cfbb04ce0a2420082911f420cac8e98fbf10c6027c2d587a50f12209c0e285d10d6e109a148cfbb08020a242d68953059e1adc4809131038a516a139c32b1c3e02bc2a281931be5085e23690ef07a508460378d8883f723e4a70882e800b1a2c2d8800483c306a4132829082430a947454077865204845bb807709321254179412182422d9c03b8317094a2a1a090c121062e2a1a090c12116f6128c03b41218a520d8c5c0407780ea2dfc0908b6503c22a1c03b80e3092e2ddc335801f09421a4c31d864b16ce2d5c2db830b13b1048603b852103c22a1c108812116fa2dfc24b84a116ee2d9c8f09119254255346f4837908662de45ba8b81018e1a642eb9311231a07ec40041e180ee04845be8a1704361bdc5bf88e5042e0c945bb81e116ea03bc2eb83cd00422d940398089010e0d3c0b7866522ee235c39184dd0f9204540388bd10d2e12ec1e7896516f1078610b8b7f0242239415381010bde0f340108089010e27bc1bd86df130e09cc1e081e0842f01dc09085210861048603b8b7f02422dd410b8a8708422d9c291849316ed085e0908b75084206144c14121935a285c03b821b16fe45dc3919183165a04845b28217079a2a1a10bca1700ee086c8bb872323062cb40908b6501de0a945aa85dd052608c4a23849716ed048650b885910e101de5bf8b7b068617fc50b842516ce108c5ba8121150e01dc10b91770e46460c152879b16aa2d9442c8b2c86870d0c5bd412182420d0e5be83430a522e02090c87108462dd42128b67165a285cab98b77079a04845b287d10eee21621b1c343084a2df21a1c5c700e90ca65be8b2d00ea0ca41118b56865301d41a385c717010c5e596817700ea06841118316864b05dc8c98ca910e50c5e0ac8b5685e72dec2128b66809b117402682e993f20aea026cef3008e0ef49e087eb0072117c228804d0c620ba416c8ff6809b093c12e82dd200a3e6c026900885d3094c9e087eb08a2117c84682d90c610aeeaab90948563011447393aa855b3fa4129903e85430efc2d0428d98522f8c1868bd284f713ac60c42618bfe09843808b170041098634a8261015e450c01042618c8e55d418095b1004109461e080208493256c7bf83ad1db10186030841c811b27dc2178493093e34ca00dc0130036249c046423b8a8a188a114c03d127a1d7439b87550fa60b842c2911709d24472104c4170205080616d85f083eb186430b851a83cb053c3738023032604c20f0c449054d077e17d82a0825b1874173833f059604b43f681a10c3a0b9c19f82cb002a448c0ecc823004106b62a889bc832f0c941244193852e09e20b9c2fb0aea092c00e86e8829f0a64a68414b83360082001c003233905260018936828b000c997411980061d3208ac0030e1902b60018748814f000c41e40718006204a037c6c303cd01ae36390ca806b018c9654031914a092a00bd09305ae40f2005c25f1dc100162a8864f0a9d000e00580170006001403885150a2200c46d683bf0aa236540c885ff112201ac6c5867b014e56e4255400b802e0014005818f03223652005c005001600fc28a85110762502c0f54017806a000e00580030062367403783b11d3a4e14001806f0062367400b800b07623a7400281390ffe05cc0d0406f8006001400581190322398a018c0050776002e0028003002e01c40058e790aaa441c9af83a31b3a115c1ba400b80de005c018800b1b3100c6037800500e200c40568e890ad6051472f82db04b610640078e31045a1d5408a90f103261ea20a2c0710bfe01aa056c06f000a0edcace8e81015a0456002818f0a2a14443ae87e5095102b60568e4d1c620b3c16a890e81d71d7c056c285229d01be00b80ad00e10016001801700e200140378df51bf202b62aa83b9220d)) (q (ReplayFast.packedGroup 6 0x118431d845b0c8e118c45684850452057c10783c3066a10742da86b482bf003c323863b115a55c420e80f500ca063c46583e1018d02960af87270115006e00781ff0c961a541e5817f003608e403280a482ff192c34a83cb001e17ac016817e8473192c34a83cb001e07fc00d80a500c608e42dc8593060e477c21842398c96003c20b85eb05461f3c34a422d924e0552114c04100723dca01ac19b006908663a78092842f00f400241ff9ae243041e38d71005a07fc6b89337218107fe4ef869483df17942f085e31342539a0f3d1830f22078200bc053002d078e0f391b90ee21a420ebc5e50bc6527a008c011287e0f6a0dcc5b12a6202e20d6d3610d29063e320835282ff023c030c06700c105b648b81591e0d045e07f897282270e9457a40f5924e22a2078d29112e63582075c087011206e206dc0cb0a0503569b38020818701dc3e380748183019437740bf8192299c2e38a68814f05dc93740a38aa60f14042d359004101fe35c8c0104f6307203ec1e7065e1b9a036c41d0851016e203842880b30a1406d405785ca4f22029c2dd1029013634a81e30041012e4c981b7110d00ee10d8270806703b4088923d2645002e01980f08007000c99b83c7000a00ec22e804d08a2002c49e848727823d9201dc3c70076012c9938468809700ec0028003078e1d1499b87eb1ece3d941149361001500ee002800308ae002c1e393370e8a115c02586950075012e170803d045a205c436403b85c20f1c3a29337008e1d64413803b21223da435e9305204623c4ad5838480771d5c37f875b105a19fc9ae86370a5a1adc35e8f6704664c142c492ef123e31da001c005078e00ec22b800b05c2114405f8745266e0a2406187550eba1d6c3ab90db0e6e20b437f80a30096072c0e488e91cda3fe411987c10abe4d743ca86370b12158430286030d7617d400180a700ae1e2c17a824080971cdc4a081410806061484882330f82045c1e9907c80770014025935f0aaa002c1fd805900fe4d7c29a83c708060a2401d80532115016616c908280974d84025405585121042029c607023a0a2417080c31cde443c3aa8759030a072c87887d3104e4dec221912709661b5a025c00b266e001434a82d9211a0a24957403b88a24cdc1e3803d05c208bc0268757090e1bfc83d908d0cfe0f4a019c67f0051002e4d68f19008e002c002804b00764c14019404ba12600f402383c7266e1d147fe82bb29021d543ae90db0e3e012c844807f2b5642047b58b7306fa072c14593531d164092025d337078e1d1415d94810eb2209c1fb804b228a038c2f991670861012e7b5803b03960fe4208403b85123daa019c2852049002e00583a3078a0f1c1dc90951e320014840805504be18e438887ad08da012a005c03300763c64228908f009a002c9e08f6a80170a2497987550eb21eb4878882700a6449c005404d8e8a0132029d095075611cc2ae838b009e1bba01dc033212a01cc00283b7031e069401d404b88a2423a01dcaf12782280c55b80cd1ed500ce0028451211e04741ad93371e32063c9138f6b0aa600f414485ff11223ff4029803300fa1d543ae86f90e6e030409f400ba11201fc84040058076002c1498fc5001600147dd821705123b848a7816d0eaa1d6422e90f1104e0214036403b801600147dd84dd244e0f142a993370bfe3ca444882891dc224ec0bf8f9929de1d543ac87ad21e2209c8938fbf00fe3ef41d68874800b001479493c1001500164d68289009600ec0028fc500163b847df80a91f7a0e9c9fb87ab0e421e843d690eb0aba10046f7932d0e5e18c407583890012016402d84bd01aa084c0888723022a06a4a06832481d73efc20391011f42558490b40a987820ea2025cee1000a3f1400584dd00963ef41e0809301524ffc2038f071dc902a6200803b21e207fc3d093f68097027c200803b074e4fdc25e87a10f5643c439080f327fe50540d5840b047d00162ff8021000a10041b2955d0aa20a24194400585124ba49c285471f7a0f2c4be840106ca002c1d29319249e1e843d68291000a06b47cc84c9062d002e075800b135a07bc770400b9f86012c794800b1f760ffc1448fc501523b841da86ec815302a47de8fc300963ca40058fbb07fe0a2408980f51f8a03ac7e1804b1e52002c7dd83ff02263efc0eb8431085618c436e8093043215fa07ac5770c624a02075c0a91f7a3f0c0258f2900163eec1ff8289022600e42f985ff1f8a0ec499682430c6216ac2bb8fbe8153002c7dd83a500963ca4144800b1f863eec1ff80a906ce493c3d087a5052243ac41380eb01ea18c2075cfc300963ca40058fbb07fe0d9c3d087ad0226154407541efa3be078a054c84d1f85002e0258f290512044c7e1800b03ae3efc03f8fbd015217cc2ff8fc5042e1bec77040a980963ca47e181130016075c7df807f1f7a4bcc3aa87ad03de3f1410b8ee10152503a0f7c04b1e523f0c089800b03ae3efc03f8fbd06ae4bcc3aa90db0f5a154c448896f266e3e6400a8ee106fa159480981ef2ac608e20f7c2ef21d616b4a06875306420adc30082cd1f55002e00585ff02fd002e7e28217001505fe2a98891266e26c2089c113004105b61d183c507723f140f78fbc82270e8c02583c7079605fc7dd812f06ce1e843d290eb104e03d60258f29064a037e89f9129242d) (q (ReplayFast.packedGroup 6 0xb743f840f78cc2090206ec8c30d2501e62ff8079004201cc1528425084607348ef809301ba13748b38475021223dc07b8bb714462fc4595826322f21e02084cee526820e5c260817709020e7207bc5f311ee2e8c5db8a231656276449089f301da1574111810880f3477c2ff80f7067600841528425012625f42fe8079020b4cc4125828c80f3008421182a5084a04dc08180dd0126073407b833b0a0e1fac3c385b3116204141d8807881ef141427c8507069600842ff80f7040a1094999809281ef141c09d834b00420a9421285df01ba024c3f5878702b24a4407b413b8276189a0adc1db069201fe26e91df00fe13ac2e58bac80ff13748ef81db09ba01fc611815b0e660bcc60b82f704c212540f0415b89ba076c03f81b702b61924010415b836e07b40ad81d883b7076c923871283b713740ed8325248e19e413f8a2901960c6455380e3175a0d1c19f81931062115c22d82212522474c01389d884ff28a40658319154e0d1c353890b240a509c98b84d7040a064c5d680e304fe20c478d864d13b2009c1818317087210a218cc347179a0614193819303c20c649028bad01c609fc4ec4327868e2f34225844d064e190c071949301090c9e55381e1088a1274608432583b6491c59941db89ba14842768b0d0d4e076c67d87da860f172403a41db89ba148458684ed060e076c5958325088a1d020edc4dd161a0c1c0ed81e0864b2334a1386a709ae081418bc1a30342021c07a43078d4e33ea0edc30709ba19ec24f8c1514520c5c33c8a2716661114a5380a7184626140659205262e0834372820717d22eb413f82a3177603b40ed926c862f0c1c33d848d18290c1e2949167060e0c5c27384e516710c5e8b38c0909d201da183c307062e13c4a7e8c00862f53f45984307a9fa307217fc2ff09fe287403a8bad17662e94182c6f10ab64b8a17fca1d00ea2eac5d684dd08ea0c1437b8baf035620d407682fe860b2eb45d28bab0356492217fc2a517350bee1b882a685eb1a1c0f040f387ee03ca179c1b7014d0b6601685a0859b0a141448f4a85874b1c92e40fb81f60c1215dc3d103560aec45a84c50d9a1fbc3e6840c85771b2c36994b707c900b61e5802c80ab0fec02a42b78cd218d205cc5b10171064e3218830816702cc0c942b580460b0a0b5c2cf02d50a4e129865c851b05d42b742718306210210fc21f10c1097e15f82fe8497249417d807c843b001412e824f1f3506c610e853f0362092a111c25d2732564a0d8c5450c3a2712042c0530a7501e603b82650492015c04282a7084a04141538423044601e2042c02100ae099404282a5036201dc4be82a50492477c21585ef124a09c47658db30d8e02fc12f42718202011404785bb00ca0dc20d8c077083e0084039852904e1021603b82650492015c8dc8477010a1a4c34a8021047a0d2c0d885b3051a1094148c27b054d0a360828e73074a360c168905484f7003c0758089119e0ce2132c07700ae003c19d834701ee0a94132841f004221540398089010e0f044f782710c821a54169867484e302fc5198c7518da356c63b4265868e015c19d80f7054a10ac02b833b068e03dc0808021026e53f470c81591e0e221443540f780ee0a9c2128105084601e40648a3f14aa29a423d8a5e80f328cc6258c2d18da01e41098859249a03da12fcc4b061a31da124c7cb1489033e06180db019e28ba120c96d18ed06c686680f08287050c47e405781c6015c0d891df08ea3da416782410d063e52120c18508c23ccc2298d531f1906c670c81e080af038c0c282410cf6477c34a86410c9e117423a8f691eea01040d882db05a23ccc02b8f5a848314a423a81e101c63da41208913178909060718f69051a172c18841e78002079c47b824908be133a0f3c327056907860f08c2103ce14a461441e783ce097c61241e79762079c59b8a2d0426301c06781e118420a945de926d0e461f248c18423181a172c93e93232a2a0904614425f8b8a301a120cc1b079e2fac27d925483c32ec40f3852103c21c246148b37145a08fe21d92d103f211e440141e19762079c59b81e109da301a0f0c1e1184a079c59b8c45145908e6a47918111d908a607591ae83c328b46038bb103ce2cdc27688eb0eea1e641528bbd01da078419f8bea83cf301c5d883490b9630a20c7c18f160e079c58585c71571083e33588da83cf0d1c56881e71571063e55c818f15a2079e1118a9e83b7079c391418f93061094582842115fe28140778345157201dc15280c908762b247cb8b0b04ca0cfc5764117822e008406ec4250dde024c03180dd0341045e01085fd022e02141e3935f0dde10a409b853500c60184046813307d906361e3935f0dde10a409b85350aaa266403040858efe02120bfced113b20634402415f99562f12042c0a30d2a1554042411791b20082000c413099a0e0c000896a81f747d4338932a814b113c30d402d81263a5c2ff8d75026e003ca7e842b07da00b43238ced2aba045c20e402d9d2e024ca7e85ff1aea04dc1f6842b001e26cc34881171391006e0ff802d001e006c0528423083e03ec4d98695003e0f0c8b392b323be045c2c5841d1aea38d207dc0a5266a07fa052c0a51afe07fc0a680a5814a1a541e586a301f617fc6ba40fb801e22ec21840a5805a006c0ff800f01f602942c581db0c86) (ReplayFast.packedGroup 6 0x8cc5d2402380f2024c8dc82b70d2a21cc214800f03a225f432380a4803701e42148625012655cc06a841304b60a941e6933104c2006c01140d580c20c6c06a402384c21e1c34a84290cf60484229826703d2008c13289d88047008c5d1425b854a024c1e680792662098421491bd082604842a0878708ea056c47b82cd17450356130867b0be600a4a44801b1b76097454985590abe157406a8f6f1986096c2008f3c84cf099c26391b9056e1a5400782670bce232a133c2350a19098e4f983ab1241008e47b85f30f0e08ac3aa87570dfe1004131909b2006429c8158fcf06ae008a132cf4513e6176c4404199808a023c0f0808b0c820b4c0cd8019052e06620e9ca5d003e13a40d581c503a615343a18729135a0432131c58904b715742af8ffe849b132c28642418252092a0c6c973058d04765278997003d008e08e86ac803b003c011801d11dd0596294818c82c7058c0b28704847f011c4114221896652b40de84e31671083e0c7813d00ed082e3cd866d02ce1a42102c9d90662474a091c123057907d680c84011e8507b679d84011fe101f603e873c83cf0bb419d935a8203003c080876506e1078e4be860f026e070a0cac1950625057e0c7815f062a0c3c657416780424e140f181670041078e0f181e7001e15440f6802102961b0c04383170c7e147410f89bf0f2507b62a88159243607d432941e38b22165c34582a700320a640f141e7879606920ecc6cb0da617e2018c29b120600c20ebc90514a100ee07785d7007506761e582d8817f01340078261033a0a942ff898303061a4c43c842100420c0467e8d7f0206461405f880e833b0cf415284df0a4a19ac4ee405780ae1d1a026c04d05ed0466277823e809b06743218119009906761a48b3502321bcc5158c1f043630140ad80cb03b1046629482f6805b192c016802081ef04443948118817f35dc266866d129d015e16281d70f1900960d08171252206944b9807903da079c012800f011222bc0a786e903a20f6c4f782a704ea0a541e583c10dde054403c91df22ce003ca7e850504e206741a5805701ee52244088077017e355202bd16700ae1e1c13287ea81ef1a1c07b41e78856082c0f341ed80f225cc0d29291054e07b420f91011bb20e620f6c079054e06940e891df12e64a442158137082a381c41782a329fa50620f3c2a7026e15242bc4025801e02241538967115d0066010808903ce00840438089079a003c91c8019136607b200cc59100420f34007801910aa376431e40198b2e076c2ca859100420f3491c800f040a008c07c802525f2006430c827b0695081601080870112080e00788ee83cf00841e6808703ce003c32081ed91c2008c47741e7a4720b4a0edc1530e3900b6016869483330a2c0cc8765054506de1469330830301140458727103d05ee14488dc82df4f349658727112505ae0f0816b04d1059e2ff82d882772314053410f84ba078203ec25d04b63b6200fc07d1306043c0e28a3b027601f4561801f1912125c64b841f23be320426e84f901de20e4648410f80ea459c64b807d1586007c6d3407d82f6327451d807d22ce01d42948c9f003e32248ef94fd18ea04ec6488167252231441a7816f049a320420f8c67021e16840f3802882f728ec03e916700ea0f34071813b175e008401691b9047a1faa03ecc97003e322403e8495193901f603e800f079a25cc0d281a102f609c404482a71bb209d444d407d82b2310c0a98075029a04e451d8c970436007c644800f02f6060403e8c9f09de06dc24a8c51193a53c432b827118b21ac414880208303325c4b886f1193e190c026417b992e007c644849318cd01f651d815300ea0cfc62c81a9249231d200fc01f158601f40bd815300ea111c22c845f029a056423191190592310c8ef8c970a62005a0bdc01f1e0e2b0a03ec07d192e53f4648801f158614a464f916700ea55cc64e8f0702cf28ec109813902b22174621407d80fa0d2400f8ac300fa28ec03a817b09fe324463a813b0356059c3358971299a0f9409c88070e52173403981a482cf01d400f8ac3147601f40bd852118ea13fc6488167043605dc247837905763204953843082f701d403e817b192206ac00f8ac30a4228ec0bb8c75086210b48c98971249105ee03a801f158628ec0bb800f014e080c2228133040e06fc232846707aa22a41c9806702761a741b98c6682cf01f41a4853100e901f603e80751476327c1828c7480fb007c2468ac2803f01f464e801f28c101f60c28873270a008200fd16700ea059c621813d03da327c0bd834b00fa3144185800529fa477c6488461133a007c64e407d8cee0604a23912f056a263403e832d053a13820b3c17b03da327c03a816718a2076c3cc879d29fa446442d8c9082cf059c44e8c9c82cf059c0bd833b18b20d340f68c9f00ea53f464884a518ea28ec633824d083e32020bdcc9702f622742518c9c83b7076c897417b992e01d40c28c43027a128c64e817b040a0014449802083db07b41a38c4283db14a40f68074840b0c545d741ed992e04f40f68c9111fe25c4335931483db0614107884a83b70aa415f931318b106de24a8497036e32720ecc527108649220dbc3cd158504ee06d80c918e9033e61c850b00ee030c2828ccd09fe332c1528ca3075e0cfc65c40c38186033c124410984ce)))) (q (q (ReplayFast.packedGroup 6 0x1a520e7c1cf03f2234a055c1db02a602ac0d240ad86a203b4056422d8be640642d989611ebd08a62ff819c801f003c3e240dd801e0372111c00f0451088600783168277003c09d4217801e08b207ac00f01e903ae00780ea840b003c11d41ff801e143a0fbc00f111d07c6007895e83cb003c3b24155801e05520eec00f03ed074e00781f08387003c4b241bd801e15a20d9c00f13dd03fe00780fe8257003c09540e7801e039a0d6c00f115d063600784088057003c0154169a7263d8a0b2c221183a06f460c4157a5f6136208bc46300050396783839a80f70bc402e896880170a94005816700f205141a3833f025a1b0c03d8f0919fe00841468cfd04f205a40678adc80f70084005864302ce0a9419f83470d8e01e40a280e500f6260c67e83c704f204bc0678d7c81cb002c3218167054a0cfc1a386c7028a06d40678311022e0a3c07283c7025d045e783845b02ae55c482940e58016190c02bc07919f1002e2ff800b06920d1c03c82a5067e0514010869503ba015c02280cf01ca20c40f140e580420114007856902961a540a286b70be6108400e8831062e0b0c18881650e0e0394aa080391dba0fec26881170b6505966418c991866316c649898f18ed033e4ec894d05ea27ca02bc00b0d2a0cfc01081dd06920d1c03c82a5028a4a440d081d100ae159c0848a51031a022406786e502ca35c4061870704ca0c420c6c01b03ad033e0108145001e22bc30785fd084220da005c347031a06b4237833f028a00844c186951afe33f421081b30212294441880cf07d2002a0d9c5fd0dcd06b6418833f069200846bf8cfd038608fa0c6c34700420d24912416b809600820a2c02101a7012c071408b80f2022c1e6898281170a9401083810036245a03fc43100fe34848b38b6f23be14140e98d2680ff53f4218406b808a2234486808a80970cf403f80ab001e012c0c6834506920a94035815300f20f1c1e5929102d64cc42d9878707fa4f04119407f868a012c1a482a500fe01ac0a98079003625f40118429102e178c373828d036e075c43d810902ce000c3c340ab8096021c1d1807f00d6054c33d859708420b4c1e38261042e1e1ca4481ed29da44044ec835c80ff01ac0258153068a01e4055833d0046021c2cb842105a61a541e382610f0e190c0ff82a500fe054c3998a15115636ec880826481570cf40258153068a02ac15281b710ae0682055c2a5069201ac025834500f201cc06980ab02ea47d4161897d02621084a4f40ab80fe078465e851f0dea4364188406b80960d1405581e5040a01ac1528349067a06dc0698ce880d7012c0d68087001e02240d980ab02a601e42cb8421067a55d4169897303421a5432a82610e2a01ac15284dd01a62ff45128c091772300c5f286d1043649a42ee81451001081619e805683cb012c0a99290835b006c0558023035a012c1a28311054a0a320d6c33d12fa012c1a282c5059605d41af85188157045c0258153000a06141a281c500f2003c0d68043102e1c0407093e32b6202bc05583a3031a06cc04b890303ca54649e0879f08ce247c3d087ab22c2186c87887190d6612cc07941e598e631bc24a826118ed06b61528117009617cc0d6801b132227641d180870d820cf40da84df0cf6165c21086fd03c906b6025807900e630b46398a3301da28cc10d81110e52201c1a48c7924d213742a0404b80f2012c152833d19fa269413c89d9035a02fc6be41ad8126012c4d28cfd078e1084a448b15025d02fe04983cb078e0f041d180790be619ec4398693162619b44c88af9035a02fa0f2caf9017f268c4f8404b81260f1c1e083450bfe0d241d185f3054a0cf467e8181134a09e46b881e5017e1e6c02580d283cb17fc2f98add13e624847a286870c5506b6305886513b106360a98087031905a64ec943681ab276421b403580ca165c169401b8bfe006c01a406d85123d6a01ac06d012617fc01a897d026e205c00782a513e617a42048973035900d603c809301aa05a41028137006a01b40f24205808a1e0c30785e90662112421441e592e607440d6c2a5036a09f40a88b1882d306b401ac0351bd9040e1ee810312b100d601188170bfe00d40b481e5026e0a942a541e5826e024c15281ad036a09f419f8d24835b00d440b85ff02d3253417a406d812605d406a925d035a097c0b480790dca0d8405991d300d9077615281b482d30354049836105de205c2ff85f313e62534440892102d2272a0d6c5ff01aa024c8fa836105de205c03c8107129a2204490816900b6160a0b4c5ff01aa024c1b0881704c5041e19581e481ab019458b874501aa019414a81372839035601a85ff00ca17cc4f98f45011e011440282a51986510c2ac8921074e088a01ac817006a01e4011809303a225cc0a881071206000c4ec8f1f10ca17fc3c3403582d201e421485e30126003c01a80ff01a905a625b80930f06004c4ec92d51e0e019c1cf410782a2023206ac1c7040a1072011c5ff003706b4011801b012601e413086250852003c2f9869310e61a548dc82b70cda39cc0b48973083a099c19e81dd23a61aa41698e19119614042d280d5129a16cc12a87ea81ab2fbc1e486e1020d008e01180450d26199c336807904c2024c2a091b9056e1a5400d86250852003c11e808f00c2190c32388cb23c60f84052c0c7059a) (q (ReplayFast.packedGroup 6 0x5142ff89f313b20a9400d804b016a0f041d183c712421a1c02b806505a6043a02bc5f3028a27cc2ae86870b0e206486d87ad011622044a6805d00f621d44b482fd03c20bbc34a845b05d635847ab40238042006e0a28073026e012c030804700ae006c000948900061aac200807c803701e4011801b012603fc0b6831080af02ec011801b00ad02ee0258061008a3c1c0494061811e024c03c84290bc6018400d8023001603fc307816d0175031e4948148817704dc4be946503ae24941f680c70a1a349400b40618bc6018204fc09f031d02a632180e6813f1084025807700f201cc5198c7318da45dc394880709464b4463b823518f1022e6b8826480fb075404f89d90152022c7a18f630b5e01047b4836506aa522439d83690ae6493c121828b0f4201f42be82cf21d643c43a98093236205a430081b70642101c0cf40a9813e27643f58ba2813f01047b486c10fd63cec2af80a9017608ac04f939881773a2c1458bef0b924dac3858f6081531fac1b289d2813f01049b591011ec2101c104805d1036172444c87b6811722f40208f4313b216b404f85f30116090c0f98021026e381c11e409f8862477c218852100fe01047b485771ec2027c2298f6510ce11cc2c095a8813f3dac010885f00ca024c07a8004811b16b4135826f2ac2023202cc233265901562f992811dba024201cc0210027034c0718021008655c40e6842d086226940fb8931053d0006000800384520082000c00300420004009906f00723d7c021811720ea01acab8800520da00f402a8ff100ba0a4c14580d3054d0156035860b0d82406402a929126610156002803d0516214472a90eb20ee1d5411782cf01e100e600980010006008408b8039218e0154360901900b20a2c04f885280b31b0480c8065054e17cc025800b00b2065c167840e80ab004c0108003218e41bc2d581171fe216cca778055143a08dc3aa82130be6436c87882a727fe0a2c1be88b68027000400180212b62004c80c80a9016a02ec80c8f5f00720a9c2f9822d00b2019499882cf032e0be419b40bb815256c47af8117025e02ec06d8a1d054e16cc03c800b00ca09340cb40bb80960a9a054c5ad2b623d7c04e8039022e41d4145885304da0b3c875876d0eaa4bcc2d9829b013e04bc054906d06ae15743a88601017601d419e8df2817756c409780a91ebe032c836865b146e11cc4599070813f16b404e828b04da43ac412876b0e3e0b3c06c8147038a1adc1a5832f065a077c0fd4013a86a00060018021022e41d481a809f2b623d7c01c80bb008a001416a91470eaa1d7486d871f0026406445e8e8b1fe216cc145855f035e0df4004906d07820004839812f2249004ead88f5f206a02ec022800505aa451c3ac88270eba1c7c3aa90eb00260f3c08b90750b5a485c06880ef1fe2157c09180e481df0a2c11881b72ac208645d340d1ab623d7c90b828b0b66037c661812f0a7a38d470384e0817756c47af9035022e41d407787550eba1d64875882701a202ec2d988bd0972406474381b681770574091871f21b656c47af8111000a02ec80c85ad01cb098c13340bbab623d7c01c88bd1d1602ec7f8828b035e0df4027906d00560f0420980e52799048e3bc835b0c26048c9cb832123a64062088c7792b623d7c088828b1d1640642d6812b06b62982095d07108b641dc8a68266822300e44299019117a474c05d8ff1064206bc091804f025641c2068d5b11ebe03bc3aa90db20ea057481a82cf05aa0344002845b20e20d6c3098753272e169480c920d138622f4745858b1fe216cc145816f06fa0f0483640efa06a4bcc8a385b305aa019425c8005036e249c14d81b2813f000c81a8021022e41bc04f8f5f0e6240640778269007a0442077c0031ebe1d5407780e284d308bc16a811180d60012077c00320ea008408b804b003e17d42fb8f5f008605742d583591cba43ac3a991b10c22183415980710e460d140868a2e813f000c010906f0b560d6481a811720ea397401c90c7013e09a480c82710eaa1d743ac90f10e3e209c9ff826101b250548a285d101de1a6410981110bee17d445b872300e21574306875284e34bcc36085b284d3000c81a8021022e41d413492f3228e16cc16a80d100ca00148f7804508b606dc0ae90710516184c68642698eaa1d64875882701bd099e83980a920da0d5c2ae87530c121a7a0aec55d2ae241b208bc9910e625462046c0091035000e0109337078e045c34a80c10006117c0ae88d9011a024a048cff504a6421a046c4590122414c0468f1f0fd6100c1194263880600da130c3fb12ad00de0e580371015068e34d911282c70964125414998e631e4519866318a903fe07f9291130503fe07f8982822b02444c140ffa2da011409b808f0c1e1a3c45f817d0c4217b2048c0910296068a048c0910b1601e407f842a812301e421591df008a1a3c03c916709f2078c19882fa8107052408a926102c61d8a017c5ad013a00bc04180910e2243ac3a982b904dd039e36480e708f9097e0ce81a484af05d41614209874e1cba03dc25700f5007600a801c816b02d410441738dca05ca12dc42702110956094865683bf0be40ef41b18a6e06c20dec1bd23e1081629b8204847f08541098a38844b33f4112882284770a74125416982d23d0a0fcc0c314a211fc38341db908e) (ReplayFast.packedGroup 6 0x14ac2d385a90b0e19f4342800d0d8238b2006c00d00e2072ca5f401b801201cc00083a3268e1eac3af8017000a1e843d690eb06ca0d5420083f30782013401c825303da3d8401f86c10aba21249f881f51ed60b3c16a9397011a3d44300801a80130f041d1807300024d1c3d08355001216fc00b85c910ce15f43a98601000a4fc416a82cf04a61eac3af884907e610043d690eb06ca00e40f68f611ed63d4436081f5011a006e02083211afe0b2a004c073000200dc2c0857d078200e40048289007e0072004c03704a615ec039800107464d1c00b80050f4e1f8c3d087ad27e20b5402c801b0102002403580910d820ab2048c3a300e600049f882cf11e502063608ff280134734239813d071600243c4406b8d823fda00dc0730002005c00283a3268e1e943d090eb0f561c843af884900364fc43d387e31c5a406c812800d027a072c8e6902108a6407a02cc017000a0e8c039800127e20b5416793470f561d7c424803704a61e843d690eb1ec200747b58f510d8218747a180411afe0b2c19091b1011901061d1807300024fc4167801701e100de00b8005074601cc00093a305aa0b3c4338285030e0f0401f801d006e082480d8273206d00fe360803913b100de00e952904e63fa2006c03f07460db43d587210e7201cc3c480d7001a026c04c813f0316062407b401b904e00fc2d69131227e00dc4808287273e17442fb81c90036068a00bc01700820e8c0398001268e1eac3af914700d60e8c00b805923e20f2c3f5405980e600049d18041859e060200ecf3b04123d8200bc0730002066c0a98087030a01141b283a300824d1c3d387e3018a080c110809d0d1a52244ec9541249e4cb4121801d00b20f2c34a8081095a12c4238809108ca246496680168123148435b84550a1a329439f40818b02208202cc19b010e0114101868d00e600041b282212912010404e89d92a8200741d1932d012e03149a387a10fa643c4875815308b61184114807700b206c404081c701d64cac0de828b21d24074810900f1c16407a040c6b7029a011443480811b11016602c809109d203ca040c19b044208a404e818301020372062c2cf02aa4fc434683dd13b100ee343803a815b485c3b3811e813b021c10f40839ff60b6c7cd4051851600d2017c6f707ca201c39488010f22460c40681ab09c6086c1a885d901da02b422091a109860a0c8ba91c900a2157c04e80c5010600ba005c00b04bd01fe005807e81ab002c08e404d8016013200fc00b003d034e00582a081a3002c44440cb80161632063c00b0de502fe00582f68177002c15740b7801634f205ac00b141502960058b5e813f002c65d408b80162bba03ec00b164101ee0058a4e80f3002c671406180162a3a02ec00b19d5015e005843080ab002c667404b80162c9a01ac00b054d00ce0058235033a0082011c00b0859007689c912c803703b407490e88017008400d83c100f200cc01a8055001606548f09394801700d4152800b003610841e583c7009601e40118145003a266c0da81030bd20cec0a5817702e20b8c0ab825b03f1007600d8089006617f4152800b07820f2c1e3804b00f2008c0a281ad0342017419d801d020a015c2ab845b08c24c5c052405d82b20d2a02bc089054a0514111833b020a07740e9892510f9015601a804b006601dc2fe82a50016006c21083cb078e01e40398023028a17cc0008057008201740448087040601844ec81ad00aa031c998898d032d018632f81b5016e087c19d832b02a2187c32981090ed1017602b801b006a00cc2fe82a500160f041e583c7009601e4011814501aa33f49ca870f0d8209e410287eb06760cac06181810ca6042202bc033006a17f4152801b07960f1c03c8023028a14d402b80d519fa09f202bc2a50a66330c29b81450112021c101805712e607447839291064602f202bc0730002051410f89d90082015201ac03300360f2c0a28695006a02fc323801b010e02241e58693054a002c210804b00460374180865f036609dc70c834a806b006c0c1801b07961a4c011830101ba1e6c005804b1c32057c0448087080a080a019c2a50016006c1e583c7009601e40118145291200a48de850d00661a4c34a81832372055c18081bf038209e2019c687021d008e0198421004500ce011877f0042008c03d8425074617fc02e82cf2202015c1e78073009600cc03e803500c2022c02b802300f610940a285ff0066012c02e82cf074601cc043821700fa0f3c880803500c21e1c1c192910479022e0a2825d11f901860a2815b05fe11d44ba81e0806b012c03a8425047e01cc0a280350032018203ed3f1000100ce025807300ee008c2128057079e28cc636823f00660a94616407b804617fc02b802100f2012c03a823f013e008403c8057009601d411f8cfd07d614f403985ff079e05141528cc300c31e1c03e405d8046015c0b5842500f600841e3806100ea17fc1e7814500160a9405a805d0fd61e1c0fe8c6d18f2241c616405d854a015c661806518c201742ba81b905a650dc2c5929080f700841e38073084a17fc0b58057079e01d400582a5047e02d403e807b03de330c4d3857522ca0d2a03dc14500f61e1c3cd88b11af901f650e8ba700662e6a03dc1450fd61e1c0618309189501860a28ba505fe04ba02ec2470742091202bc0210242))) (q (ReplayFast.packedGroup 6 0x3412e82cf02ce0b9c9f880150fe601b43c3811a802f009412e8009059e004c00b81670b663dd4360902b00a2214a00bc093001b08a400640098016002400b85a3003e0804012401fa3e2006611485b2802f024c1e3818102ce0024005802504ba17ea004c1810016004c0048229004a097416d88b88013002c6bf8009002e009412e82d10402059c19e86591f6d005e00582db00490026005820f001635fc012825d05a208040b3821d02c63eda003c0bf0a520d2423a80570012078400387da801314a432180a9002e0bfa003c02b171e128c5148021000e002405b400780e6002400d80c90426043408c8729100e006405d80cb07ca071400f81c501c6005400387ea803f13740f08c1d092a128c46f8c17155a414c1c9808902750066004801b019200540e2867b00061e6c00f8035010e022400c80290c820adc04a8297119e1fac0d986a90696066407c81f0803f006c0018073019204640048015038a465c1e087eb009a46a40b2906114f50026004801b0192071400bc021067e0d1c00b8033001a456c6f04017868e002c3c28045010a041c961801f2675002600d801502ce0084004807301924f6c3f586c3025a1b1c321833f068e00bc0a791d3016601bc3278043002e021c044803503ca322c02681e1018e009c0e18449007625d408584e31a55010e00581c5024e00ac09e82d11e4d007e005801523ea05d412b80fb025a4f2c00f404190de09741278fe6807f03ec96140398746006a01bc8532055007e0bd880505be276200ec2891e4d006e00d8056802b008400a86290072019412c80350d820a6c00e868f012625f4022801f00660cec9488542803b1b0400a8629007208a401b800c802b00e4360817b13b2059c4f9825d002a0074360803902f600be0b389f305ea2762011c5330a7a15b42b8857501ba084200ac01504a2015a00ac015005e008a01ec28505a20b6c7cf4039802a1e140e680210c164a4436e802280670bb4084800a801f019402291ef001e023a00ac033002a059c45e80212b62033a019c01502ce008403282d2802b00cc45e8003002a00de0bd89d913e61a0401a829d0536049400f82cf021e21fc90389f3219e475c490874b1da21574441401f93b2002c1258052802b22f44ec817b100a0b7c00582ed002a15b401a806906760a7409886e902e602e41f74015917a05ec40289d905be002c00f800d0d1e024c0328015058203fca4a401f917a27cc4ec8ed102fe1a540d2801f218500ce05893e301c2038c8bf8049068a002c1258108805f3dbc01a402b831e007e0178037009600cc03e801f09da0d24030401f805e00dc0258349005e0184017801f005600cc03e80370096086c066833f011606a44d69232806f00bc2e5801e806700bc00f85290b96012a017c02f0b8a17245608529158d00be2e481bb069214840158023006617142e48ac700ea2afc1408aaf03262b1401783e1082650dc97581ff09fe19348f54033860e00ac70d88030d4a036c709402f8b92148402b80231ede0e3ca26402b93fa02d42e4818e8017002c29480d0805346e40b3905c801700dc015800b1562010c0688037005201d40158a2f0072010491488030d4a064c61f80c31c2500a601b81c5007e0342005c0d1006600f401b8029187e29440158a2f0072010437b8075173a16040688c390186038c27f81cf028604e4005402994a200ac01b8a2f0072010491488071066246c01e8075005230aca89802e8053294401e803700ea00ac5178039008248a4403883310021fa45ce85811a26076461d877d079e3dbc06980291871010602081c5005600dc01f8c4709d630e2021c4a314a1010601b802b00ea13b401b8c38807f0d2403a4039803e00de0158039038a00fc2e3803714a61b646224037806e291419f8037148200fc01c81c500561cb411c4037808200ac01c803f188a13b40c98a5109ba008403984a3006e069c155813903a2063a020c33f005600fc37b8039038a01043578c448083290452583e510061a94709948f049100fe01c81c501aa01ec0158215004201cc08c810d00ba1c9419f86a5013e492c01584ed00a900e601c80a5069201742e58054807300e401ec34901a100e62e48076806f1da405389e28057310447d8078804b00840048092803b00b400e801b0416477c9e08529004200943bf8229001246e40af823d0f0e02fa00ec01b003a0bac0ed401da3be07a400d820b0a52095401080350696060400c833304f5006e08a81cd004a260a00bd1f524ba04b48f5401180120082006c009001a0e8c1e382010d061a1c85693f127460a1417486c1206500361e3800d0012080434a83a3021e3f3c9f893a3050a08743608fa6801b00241d183c70322080434a8a5105da003400b810f0021005e0c8820114a24d1c3d5878f063a0bbc0f3846a802300f46f190ad008600445808285214e40ac09a80af005500360c8803d04021a5452882ed045e4fc43aa875d21e21cdc3f28141241612b40e28471021e429c77b84b31bce038c85182611ee900261d18009007201cc00093470f561d7c00b87a5104e1e84875836507963da4a76914701be0b3c6d98107204500261e080090af6013401c800d0fd60a2400f400d80e600041d193470f461bfc00480390f4a209c00d87170f561d7c00b8005007e21242e985cf00b2) (q (ReplayFast.packedGroup 4 0x41442b803100460422007cffd01e20ab2000c073000215ec4be8137030a0114007808f0f06360c3c38ff303d6013c03f87a10b021eb40b0881b0a42016a00fc01912fa04dc00b82cf00120094022818d001e1e0c10388b129c208a4013824f003d009e0398001207e41fc16b8113212a116c84640258032005c1678013004a001417082d5004e40fc0b3805e804f01cc000897d045242547b4945701420c848989022804b00644be8017059e002412782d105b608040b38f9b1f6e096411d81048033005c16780090022097416882db003208040b380f11f6d00660098009001a005c167801104ba093c16880870336006400f803f043e0f2c19085b31e7e44c47f3401f85a2014c0b38fec80330e8c16782590d8208a412081b7202a412c7ad828b0159005e00c8017002a00e49f84019806a0a2c00b86c1001a004c039800104ba08a401b8f74802f0034009801704521fac3c382891c45005e00c800d802601cc1b280a3008e003400583450676000412e824f01821fac01a914705161d5442990f10082474c803826109660f1c0f1400d80e6030405183650002097412782dd0106118c17440098b4600246bf8cfd002600348f8804523de018c03382e5004a00b40be824f0676089418f8133110a2202006c00901260e8c0098025002e) (ReplayFast.packedGroup 3 0x84003800b003601cc0088001000600240228005010e066c01a81e1001a014c22d9335001e00541068ba9092a2eb2007c00b03c20c34026810123ea2f6428f803b17b900360cd808705620114094823b007e05e4083822101fa03ac05e40098006001c005801b00220b6c1688201000a4a440788311003a1cc401e40038036000433d80030012001404381990069002600d80030d2a08d40148007000a02ac01a834b01e209ea003c001068e02fa002c0070003005c00f825d0026002400682cf044e00641298001000a0b54170857b12fa07440d0800f04b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37033 : (runProg 6 (evenMask 217) (s37033,get4 s37033 0) p37033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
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
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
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
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h44 h54 h72 h82 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u54 (R u49 (R u18 Z2548 18) 49) 54)
  have u118 := (R u54 Z2753 54)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,Z7354,(R u1 Z3 1)⟩,⟨(R u15 Z739 15),(R Z4738 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u54 Z1943 54),(R (R Z5280 u84 84) u102 102),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2912,Z6147,Z2912,Z2912⟩⟩,⟨⟨Z164,(R Z3996 u72 72),(R Z7659 u92 92),Z164⟩,⟨Z1075,Z4907,Z1075,Z1075⟩,⟨Z2229,(R Z5394 u86 86),Z2229,Z2229⟩,⟨Z3086,Z6547,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),(R Z4206 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5023 u102 102),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u106 Z2381 106),(R Z5753 u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3323,Z6809,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1783,(R Z5164 u102 102),Z1783,Z1783⟩,⟨Z2665,Z5955,Z2665,Z2665⟩,⟨Z3572,Z7008,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7430 u92 92),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4771 u72 72) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2062 104),(R Z5308 u84 84),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2953 113),Z6271,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4048 u72 72),Z7744,(R u1 Z206 1)⟩,⟨Z1174,(R Z4929 u84 84),Z1174,Z1174⟩,⟨(R u44 Z2260 44),(R Z5417 u86 86),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3140 63),Z6599,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4266 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,Z5051,Z1447,Z1447⟩,⟨Z2454,Z5780,Z2454,Z2454⟩,⟨Z3380,Z6878,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4574,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1817,(R (R Z5196 u84 84) u86 86),Z1817,Z1817⟩,⟨(R Z2698 u84 84),Z5999,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3632,(R Z7070 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3843,(R Z7577 u92 92),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z941 u17 17),(R Z4814 u72 72),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2107 u42 42),(R Z5336 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3002,Z6347,Z3002,Z3002⟩⟩,⟨⟨Z249,Z4106,Z249,Z249⟩,⟨Z1265,(R Z4948 u86 86),Z1265,Z1265⟩,⟨Z2317,Z5547,Z2317,Z2317⟩,⟨Z3209,Z6691,Z3209,Z3209⟩⟩,⟨⟨(R Z482 u42 42),(R Z4308 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u94 Z1533 94),(R Z5076 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2532 113),(R Z5813 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,Z6931,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1851 104),(R Z5223 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u54 Z2761 54),Z6052,(R u54 Z2761 54),(R u54 Z2761 54)⟩,⟨Z3668,(R Z7112 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,Z7619,(R u65 Z115 65)⟩,⟨Z990,(R (R Z4870 u72 72) u102 102),Z990,Z990⟩,⟨(R u106 Z2181 106),(R Z5376 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3035 63),(R Z6456 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4142,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u18 Z1308 18),(R Z4982 u102 102),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2351,Z5577,Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R Z6736 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z4370,Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5113,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2606 49),Z5858,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3498,(R Z6973 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z706,Z4700,Z706,Z706⟩,⟨Z1911,(R Z5245 u84 84),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6100,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3726,Z7169,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3762,Z7385,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R Z4746 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,(R (R Z5284 u84 84) u102 102),Z1989,Z1989⟩,⟨(R u49 Z2921 49),Z6159,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z182,(R (R Z4014 u72 72) u102 102),(R Z7666 u92 92),Z182⟩,⟨(R u54 (R u18 Z1095 18) 54),Z4915,(R u54 (R u18 Z1095 18) 54),(R u54 (R u18 Z1095 18) 54)⟩,⟨(R Z2236 u108 108),(R Z5405 u86 86),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3093,Z6559,Z3093,Z3093⟩⟩,⟨⟨(R Z374 u24 24),(R Z4232 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1396,(R Z5027 u102 102),Z1396,Z1396⟩,⟨Z2390,(R Z5758 u102 102),Z2390,Z2390⟩,⟨Z3327,Z6815,Z3327,Z3327⟩⟩,⟨⟨(R u44 Z569 44),Z4494,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1788,Z5178,Z1788,Z1788⟩,⟨(R Z2669 u50 50),Z5960,(R Z2669 u50 50),(R Z2669 u50 50)⟩,⟨Z3578,Z7015,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3814,Z7447,(R u65 Z32 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u50 50),(R (R Z4780 u72 72) u84 84),(R (R u18 (R Z886 u17 17) 18) u50 50),(R (R u18 (R Z886 u17 17) 18) u50 50)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5312 u84 84),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z2965,Z6291,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),Z4062,Z7758,(R u1 Z213 1)⟩,⟨Z1235,(R Z4934 u84 84),Z1235,Z1235⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5497,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u127 Z3154 127),Z6615,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4279 u86 86) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u30 30),(R (R Z5057 u84 84) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z5790 u102 102),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3395,(R Z6889 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z621 15),Z4584,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1822,(R (R Z5202 u84 84) u86 86),Z1822,Z1822⟩,⟨(R u54 (R u49 Z2705 49) 54),Z6015,(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩,⟨Z3639,Z7081,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7593,(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z4820 u72 72),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2113 106),(R Z5342 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3006,Z6411,Z3006,Z3006⟩⟩,⟨⟨Z261,Z4116,Z261,Z261⟩,⟨Z1285,(R Z4957 u102 102),Z1285,Z1285⟩,⟨Z2327,(R Z5553 u102 102),Z2327,Z2327⟩,⟨(R (R Z3224 u118 118) u128 128),Z6707,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨Z486,Z4316,Z486,Z486⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5082 u86 86),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2536 113),Z5824,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,Z6940,Z3460,Z3460⟩⟩,⟨⟨Z682,Z4644,Z682,Z682⟩,⟨Z1860,(R Z5229 u84 84),Z1860,Z1860⟩,⟨(R u54 Z2769 54),Z6064,(R u54 Z2769 54),(R u54 Z2769 54)⟩,⟨Z3680,Z7128,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7629,(R u65 Z126 65)⟩,⟨Z1032,(R (R Z4875 u72 72) u102 102),Z1032,Z1032⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5380 u86 86),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3049 127),(R Z6464 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4160,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1324,Z4989,Z1324,Z1324⟩,⟨Z2358,Z5584,Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z6745,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4404,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1734 u42 42),Z5151,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2622 113),Z5863,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,(R Z6979 u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u94 Z716 94),Z4712,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1919 u102 102),(R Z5254 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z6117,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3733,(R Z7320 u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7413,(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R (R Z4752 u72 72) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2002 u40 40),(R Z5299 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),Z6236,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4026 u72 72),(R Z7682 u92 92),(R Z191 u84 84)⟩,⟨(R Z1153 u24 24),Z4919,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R Z5409 u86 86),Z2241,Z2241⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z6571,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4248 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1403,Z5034,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5763,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,(R Z6821 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u44 Z581 44),Z4508,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1799,Z5183,Z1799,Z1799⟩,⟨Z2681,Z5979,Z2681,Z2681⟩,⟨Z3589,Z7031,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,Z7478,(R u1 Z37 1)⟩,⟨Z917,(R (R Z4789 u72 72) u86 86),Z917,Z917⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R Z5323 u86 86),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨(R Z2987 u50 50),Z6311,(R Z2987 u50 50),(R Z2987 u50 50)⟩⟩,⟨⟨(R u65 Z227 65),Z4076,Z7775,(R u65 Z227 65)⟩,⟨Z1241,(R Z4938 u86 86),Z1241,Z1241⟩,⟨(R u44 (R Z2268 u42 42) 44),Z5515,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨(R u127 Z3165 127),Z6627,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4292 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1481 94),(R Z5068 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R Z5803 u102 102),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨Z3413,Z6895,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z634 15),(R Z4600 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u44 Z1832 44),(R (R Z5206 u84 84) u86 86),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2738 113),Z6027,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7099,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,Z7599,(R u1 Z90 1)⟩,⟨(R u18 Z973 18),(R Z4824 u72 72),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u106 Z2167 106),(R Z5349 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3011 106),Z6435,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z268,(R Z4126 u86 86),Z268,Z268⟩,⟨(R u18 Z1290 18),(R Z4970 u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2341,(R Z5557 u102 102),Z2341,Z2341⟩,⟨(R u63 Z3236 63),Z6716,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z496,(R Z4336 u102 102),Z496,Z496⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5086 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z5831,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,(R Z6959 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R Z694 u30 30),Z4678,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1873,(R Z5233 u84 84),Z1873,Z1873⟩,⟨(R u54 (R Z2778 u50 50) 54),Z6072,(R u54 (R Z2778 u50 50) 54),(R u54 (R Z2778 u50 50) 54)⟩,⟨Z3688,Z7136,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3978 u72 72),(R Z7646 u92 92),(R u65 Z130 65)⟩,⟨(R Z1049 u17 17),(R Z4890 u72 72),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2189,(R (R Z5385 u86 86) u102 102),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R Z6483 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4174,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1343,(R Z5012 u102 102),Z1343,Z1343⟩,⟨Z2368,Z5641,Z2368,Z2368⟩,⟨(R u63 Z3267 63),Z6769,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4422,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u106 Z1752 106),Z5155,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2633 113),Z5870,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,Z6995,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z727 15),Z4720,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1929,(R Z5269 u84 84),Z1929,Z1929⟩,⟨Z2855,(R Z6123 u92 92),Z2855,Z2855⟩,⟨Z3739,(R Z7333 u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R Z7424 u92 92),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4760 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2009 104),(R Z5303 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2943 113),Z6256,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4034 u72 72),Z7735,(R u1 Z195 1)⟩,⟨(R u88 Z1159 88),(R Z4923 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2250 44),(R Z5413 u86 86),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3127 63),Z6587,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4258 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1410,Z5046,Z1410,Z1410⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5776,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,(R Z6828 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z586,(R Z4556 u102 102),Z586,Z586⟩,⟨Z1812,Z5189,Z1812,Z1812⟩,⟨Z2694,Z5991,Z2694,Z2694⟩,⟨Z3595,(R Z7056 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3832,(R Z7570 u92 92),(R u18 (R u1 Z41 1) 18)⟩,⟨Z927,(R (R Z4795 u72 72) u86 86),Z927,Z927⟩,⟨Z2099,(R (R Z5331 u86 86) u102 102),Z2099,Z2099⟩,⟨Z2992,Z6328,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),Z4092,Z7812,(R u65 Z238 65)⟩,⟨Z1254,(R (R Z4943 u86 86) u102 102),Z1254,Z1254⟩,⟨Z2304,(R Z5523 u102 102),Z2304,Z2304⟩,⟨(R u54 Z3185 54),Z6663,(R u54 Z3185 54),(R u54 Z3185 54)⟩⟩,⟨⟨Z459,(R Z4300 u86 86),Z459,Z459⟩,⟨(R Z1499 u95 95),(R Z5072 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2528 113),(R Z5809 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,Z6919,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z656 79),(R Z4612 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1845 104),(R (R Z5213 u84 84) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2745 113),Z6039,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z7106,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,Z7606,(R u1 Z101 1)⟩,⟨Z980,(R Z4862 u72 72),Z980,Z980⟩,⟨(R u106 Z2171 106),(R Z5360 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3023 63),Z6447,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z272,Z4134,Z272,Z272⟩,⟨Z1298,Z4975,Z1298,Z1298⟩,⟨Z2345,Z5572,Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z6728,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4356,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5109,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z5854,Z2594,Z2594⟩,⟨Z3491,Z6967,Z3491,Z3491⟩⟩,⟨⟨Z702,Z4688,Z702,Z702⟩,⟨Z1893,(R Z5239 u84 84),Z1893,Z1893⟩,⟨(R u63 Z2815 63),Z6088,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,Z7149,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3988 u72 72) u86 86),(R Z7652 u92 92),Z160⟩,⟨(R Z1070 u86 86),(R Z4896 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2197 44),(R (R Z5389 u86 86) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3068,Z6535,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4186,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,Z5018,Z1381,Z1381⟩,⟨(R u106 Z2375 106),(R Z5678 u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3317,Z6785,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),Z4454,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,(R Z5160 u102 102),Z1765,Z1765⟩,⟨Z2645,Z5890,Z2645,Z2645⟩,⟨Z3553,Z7001,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z732 15),Z4732,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1933,(R Z5275 u84 84),Z1933,Z1933⟩,⟨(R (R Z2884 u24 24) u40 40),Z6135,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3746,(R Z7339 u92 92),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z7359,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R Z4741 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u54 Z1944 54),(R (R Z5281 u84 84) u102 102),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u49 Z2914 49),Z6148,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z165,(R Z3998 u72 72),(R Z7661 u92 92),Z165⟩,⟨(R u18 Z1082 18),Z4908,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2230,(R Z5395 u86 86),Z2230,Z2230⟩,⟨(R u44 Z3087 44),Z6548,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4214 u84 84),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5024 u102 102),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2384,(R Z5755 u102 102),Z2384,Z2384⟩,⟨Z3324,Z6810,Z3324,Z3324⟩⟩,⟨⟨Z562,(R Z4478 u102 102),Z562,Z562⟩,⟨Z1785,Z5166,Z1785,Z1785⟩,⟨Z2666,Z5956,Z2666,Z2666⟩,⟨Z3574,Z7010,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7431 u92 92),(R u65 Z28 65)⟩,⟨(R u18 Z875 18),(R (R Z4774 u72 72) u84 84),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u104 Z2064 104),(R Z5309 u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2955 113),Z6272,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4052,Z7745,(R u1 Z207 1)⟩,⟨(R Z1181 u95 95),(R Z4931 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u44 Z2261 44),(R Z5422 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3151 127),Z6600,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4274 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1468 u30 30),Z5052,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u44 Z2466 44),Z5781,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3392,Z6882,Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4576,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1818,(R (R Z5198 u84 84) u86 86),Z1818,Z1818⟩,⟨(R Z2699 u84 84),Z6000,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3633,Z7073,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,Z7588,(R u65 Z62 65)⟩,⟨Z961,(R Z4816 u72 72),Z961,Z961⟩,⟨(R Z2108 u42 42),(R Z5337 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3003 106),Z6348,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z256,Z4108,Z256,Z256⟩,⟨Z1273,(R Z4949 u86 86),Z1273,Z1273⟩,⟨Z2318,Z5549,Z2318,Z2318⟩,⟨(R u94 Z3210 94),Z6692,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4310 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u94 Z1536 94),(R Z5078 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2533 113),(R Z5814 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,(R Z6934 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z669,Z4634,Z669,Z669⟩,⟨Z1854,(R Z5225 u84 84),Z1854,Z1854⟩,⟨(R u54 Z2763 54),(R Z6055 u92 92),(R u54 Z2763 54),(R u54 Z2763 54)⟩,⟨Z3670,(R Z7114 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,Z7620,(R u65 Z116 65)⟩,⟨Z1023,(R (R Z4871 u72 72) u102 102),Z1023,Z1023⟩,⟨(R u106 Z2182 106),(R Z5377 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3036 63),(R Z6459 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4152,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R Z1311 u30 30),Z4985,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2352,Z5581,Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z6738,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4374,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z5859,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3505,(R Z6974 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u94 Z707 94),Z4704,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1912,(R Z5246 u84 84),Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6108,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3729,Z7171,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,Z7392,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z4748 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,(R Z5288 u84 84),Z1990,Z1990⟩,⟨(R u49 Z2926 49),Z6160,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4016 u72 72) u102 102),(R Z7674 u92 92),(R (R Z188 u72 72) u84 84)⟩,⟨Z1129,Z4916,Z1129,Z1129⟩,⟨(R Z2237 u108 108),(R Z5406 u86 86),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,Z6560,Z3099,Z3099⟩⟩,⟨⟨(R Z375 u40 40),(R Z4238 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1397,(R Z5028 u102 102),Z1397,Z1397⟩,⟨(R u106 Z2393 106),(R Z5759 u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3328,Z6817,Z3328,Z3328⟩⟩,⟨⟨(R u44 Z578 44),Z4498,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1789,Z5179,Z1789,Z1789⟩,⟨(R Z2670 u50 50),Z5967,(R Z2670 u50 50),(R Z2670 u50 50)⟩,⟨Z3579,Z7023,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,Z7450,(R u65 Z34 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u50 50),(R (R Z4781 u72 72) u84 84),(R (R u18 (R Z887 u17 17) 18) u50 50),(R (R u18 (R Z887 u17 17) 18) u50 50)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z5313 u86 86),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨Z2972,Z6292,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z221 65),Z4064,Z7763,(R u65 Z221 65)⟩,⟨Z1236,(R Z4935 u84 84),Z1236,Z1236⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5505,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u127 Z3162 127),Z6616,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4280 u86 86) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1478 94),(R Z5063 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2514 49),(R Z5791 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z6891,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z622 15),Z4588,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u44 Z1826 44),(R (R Z5203 u84 84) u86 86),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6016,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3641,(R Z7095 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7594,(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R Z4821 u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2115 106),(R (R Z5343 u86 86) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3007 106),Z6412,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z262,Z4120,Z262,Z262⟩,⟨Z1286,Z4964,Z1286,Z1286⟩,⟨Z2329,(R Z5554 u102 102),Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z6708,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z488,Z4318,Z488,Z488⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5083 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2537 113),Z5826,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z6942,Z3462,Z3462⟩⟩,⟨⟨Z689,Z4646,Z689,Z689⟩,⟨(R u104 Z1863 104),(R Z5230 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u54 Z2773 54),Z6067,(R u54 Z2773 54),(R u54 Z2773 54)⟩,⟨Z3682,Z7129,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z7631,(R u65 Z127 65)⟩,⟨(R Z1045 u17 17),(R Z4877 u72 72),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5381 u86 86),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3050 127),(R Z6472 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4168,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 Z1333 94),Z4990,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2362,Z5585,Z2362,Z2362⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z6747,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u15 Z524 15),Z4406,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1735 u50 50),Z5152,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u113 Z2623 113),Z5864,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3524,(R Z6981 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u94 Z717 94),Z4714,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1920 u102 102),(R Z5256 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6119,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,Z7322,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,Z7419,(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R Z4754 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2004 104),(R Z5300 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),Z6244,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4028 u72 72),(R Z7684 u92 92),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1154 u24 24),Z4920,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2247 44),(R Z5410 u86 86),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),Z6572,(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4250 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,Z5042,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5766,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z6823 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u44 Z583 44),Z4510,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1800,Z5184,Z1800,Z1800⟩,⟨Z2684,Z5980,Z2684,Z2684⟩,⟨Z3591,Z7033,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3829,Z7487,(R u18 (R u1 Z38 1) 18)⟩,⟨Z922,(R (R (R Z4790 u72 72) u86 86) u102 102),Z922,Z922⟩,⟨Z2083,(R Z5325 u86 86),Z2083,Z2083⟩,⟨(R (R Z2989 u42 42) u50 50),Z6312,(R (R Z2989 u42 42) u50 50),(R (R Z2989 u42 42) u50 50)⟩⟩,⟨⟨(R u65 Z232 65),Z4082,Z7791,(R u65 Z232 65)⟩,⟨Z1242,(R Z4939 u86 86),Z1242,Z1242⟩,⟨Z2295,Z5517,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6628,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4294 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1482 94),(R Z5069 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2525 113),(R Z5805 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3415,Z6898,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z645 79),(R Z4604 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u44 Z1833 44),(R (R Z5207 u84 84) u86 86),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2739 113),Z6028,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,Z7101,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7601,(R u1 Z91 1)⟩,⟨(R u18 Z974 18),(R Z4825 u72 72),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u106 Z2168 106),(R Z5350 u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3013,Z6436,Z3013,Z3013⟩⟩,⟨⟨Z269,(R Z4128 u86 86),Z269,Z269⟩,⟨Z1291,Z4971,Z1291,Z1291⟩,⟨Z2342,(R Z5558 u102 102),Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z6719 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4346,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1659,(R Z5087 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2570 113),Z5833,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,Z6961,Z3467,Z3467⟩⟩,⟨⟨(R Z695 u30 30),Z4680,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1880,(R Z5234 u84 84),Z1880,Z1880⟩,⟨(R u54 (R Z2779 u50 50) 54),Z6079,(R u54 (R Z2779 u50 50) 54),(R u54 (R Z2779 u50 50) 54)⟩,⟨Z3697,Z7137,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,(R Z3980 u72 72),(R Z7648 u92 92),Z141⟩,⟨Z1063,(R Z4892 u72 72),Z1063,Z1063⟩,⟨(R u44 Z2191 44),(R (R Z5386 u86 86) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),(R Z6484 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4176,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1363,Z5015,Z1363,Z1363⟩,⟨(R Z2369 u42 42),Z5645,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3269 63),Z6776,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4432,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u106 Z1753 106),Z5156,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2634 113),Z5872,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,Z6997,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z728 15),Z4724,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u54 Z1930 54),(R Z5271 u84 84),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2859,(R Z6124 u92 92),Z2859,Z2859⟩,⟨Z3741,(R Z7334 u92 92),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R Z7425 u92 92),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4764 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2010 104),(R Z5305 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2946 113),Z6260,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4036 u72 72),Z7738,(R u1 Z199 1)⟩,⟨(R u88 Z1161 88),(R Z4924 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2251 44),(R Z5414 u86 86),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3128 63),Z6588,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4259 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,Z5047,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5777,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z6848,Z3372,Z3372⟩⟩,⟨⟨Z593,Z4560,Z593,Z593⟩,⟨Z1813,(R (R Z5193 u84 84) u86 86),Z1813,Z1813⟩,⟨(R Z2695 u84 84),Z5992,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3596,Z7065,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R Z7572 u92 92),(R u1 Z42 1)⟩,⟨Z936,(R (R Z4796 u72 72) u86 86),Z936,Z936⟩,⟨Z2102,(R Z5332 u86 86),Z2102,Z2102⟩,⟨(R u106 Z2994 106),Z6335,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4098,Z7816,(R u65 Z239 65)⟩,⟨(R Z1259 u17 17),(R Z4944 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2305,Z5529,Z2305,Z2305⟩,⟨(R u54 Z3188 54),Z6664,(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨Z460,(R Z4302 u86 86),Z460,Z460⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5073 u86 86),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2529 113),(R Z5810 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3433,(R Z6920 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z657 79),(R Z4616 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1847,(R Z5218 u84 84),Z1847,Z1847⟩,⟨(R Z2750 u118 118),Z6040,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3663,(R Z7108 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,Z7608,(R u1 Z103 1)⟩,⟨(R u18 Z984 18),(R Z4863 u72 72),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u106 Z2172 106),(R Z5361 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3024 63),Z6448,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z273,Z4136,Z273,Z273⟩,⟨(R u18 Z1302 18),Z4976,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2347,Z5573,Z2347,Z2347⟩,⟨(R u63 Z3244 63),Z6732,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4362,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5110,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),Z5855,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,Z6968,Z3493,Z3493⟩⟩,⟨⟨(R u94 Z703 94),Z4692,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1894,(R Z5241 u84 84),Z1894,Z1894⟩,⟨(R u63 Z2824 63),Z6091,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3704,Z7151,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z161,(R Z3990 u72 72),(R Z7654 u92 92),Z161⟩,⟨(R Z1071 u86 86),(R Z4897 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2198 44),(R Z5391 u86 86),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3071,Z6536,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,Z5019,Z1382,Z1382⟩,⟨Z2377,Z5683,Z2377,Z2377⟩,⟨Z3318,Z6792,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),Z4456,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1770,(R Z5161 u102 102),Z1770,Z1770⟩,⟨Z2647,Z5914,Z2647,Z2647⟩,⟨Z3561,Z7003,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4734 u72 72) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u54 Z1934 54),(R Z5276 u84 84),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u88 Z2892 88),Z6136,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3747,(R Z7340 u92 92),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7367,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R (R Z4742 u72 72) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1946 u40 40),(R (R Z5282 u84 84) u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2917 49),Z6155,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z167,(R Z4002 u72 72),(R Z7663 u92 92),Z167⟩,⟨(R u54 (R u18 Z1083 18) 54),Z4911,(R u54 (R u18 Z1083 18) 54),(R u54 (R u18 Z1083 18) 54)⟩,⟨Z2231,(R Z5403 u86 86),Z2231,Z2231⟩,⟨(R u44 Z3088 44),Z6555,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z354,(R (R Z4218 u84 84) u102 102),Z354,Z354⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5025 u102 102),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u106 Z2386 106),(R Z5756 u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3325,Z6812,Z3325,Z3325⟩⟩,⟨⟨Z565,Z4482,Z565,Z565⟩,⟨Z1786,Z5168,Z1786,Z1786⟩,⟨Z2667,Z5957,Z2667,Z2667⟩,⟨Z3575,Z7012,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R Z7433 u92 92),(R u65 Z29 65)⟩,⟨(R u18 Z876 18),(R (R (R Z4775 u72 72) u84 84) u102 102),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R u104 Z2073 104),(R Z5310 u84 84),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2956 113),Z6279,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4058 u86 86),Z7747,(R u1 Z211 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4932 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u44 Z2262 44),Z5429,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3152 127),Z6607,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4276 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1469 u30 30),Z5053,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2467 44),Z5784,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3393,Z6886,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4580,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u44 Z1820 44),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2700,Z6007,Z2700,Z2700⟩,⟨Z3635,Z7076,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,Z7589,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R (R Z4817 u72 72) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2110 106),(R Z5338 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3004,(R Z6404 u92 92),Z3004,Z3004⟩⟩,⟨⟨Z258,Z4112,Z258,Z258⟩,⟨Z1282,(R Z4950 u86 86),Z1282,Z1282⟩,⟨Z2319,Z5550,Z2319,Z2319⟩,⟨(R u94 Z3213 94),Z6699,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4312 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R (R Z5079 u86 86) u102 102),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u113 Z2534 113),(R Z5816 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,Z6936,Z3456,Z3456⟩⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨(R u104 Z1856 104),(R (R Z5226 u84 84) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u54 Z2767 54),(R Z6056 u92 92),(R u54 Z2767 54),(R u54 Z2767 54)⟩,⟨Z3671,(R Z7115 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,Z7622,(R u65 Z117 65)⟩,⟨Z1025,(R (R Z4872 u72 72) u102 102),Z1025,Z1025⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5378 u86 86),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3037 63),(R Z6460 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4154 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u94 Z1320 94),Z4987,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2356,Z5582,Z2356,Z2356⟩,⟨(R u127 Z3257 127),Z6739,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4392,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1712,(R Z5118 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z5860,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,(R Z6976 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u94 Z714 94),Z4706,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1917,(R (R Z5249 u84 84) u102 102),Z1917,Z1917⟩,⟨(R u127 Z2841 127),Z6111,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3730,(R Z7295 u92 92),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,Z7396,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R Z4749 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1998 u40 40),(R Z5290 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2927 49),Z6167,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4018 u72 72),(R Z7675 u92 92),(R Z189 u72 72)⟩,⟨Z1141,Z4917,Z1141,Z1141⟩,⟨(R Z2238 u108 108),(R Z5407 u86 86),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3118 u108 108) u128 128),Z6567,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4240 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1398,Z5030,Z1398,Z1398⟩,⟨(R Z2398 u102 102),(R Z5760 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3342,(R Z6819 u92 92),Z3342,Z3342⟩⟩,⟨⟨Z579,Z4500,Z579,Z579⟩,⟨Z1791,Z5181,Z1791,Z1791⟩,⟨(R Z2671 u50 50),Z5968,(R Z2671 u50 50),(R Z2671 u50 50)⟩,⟨Z3582,Z7024,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z7460,Z35⟩,⟨(R (R u18 (R Z888 u17 17) 18) u50 50),(R (R Z4782 u72 72) u84 84),(R (R u18 (R Z888 u17 17) 18) u50 50),(R (R u18 (R Z888 u17 17) 18) u50 50)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R (R Z5318 u86 86) u102 102),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨Z2978,(R Z6301 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z225 65),Z4068,Z7767,(R u65 Z225 65)⟩,⟨Z1238,(R Z4936 u84 84),Z1238,Z1238⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5511,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨(R u127 Z3163 127),Z6619,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4282 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1479 94),(R (R Z5064 u84 84) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2515 49),(R Z5792 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,Z6892,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z630 15),(R Z4590 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u44 Z1827 44),(R (R Z5204 u84 84) u86 86),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6019,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3642,Z7097,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z7596,(R u65 Z70 65)⟩,⟨Z969,(R Z4822 u72 72),Z969,Z969⟩,⟨(R u106 Z2116 106),(R Z5346 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3008 106),Z6416,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z263,(R Z4122 u84 84),Z263,Z263⟩,⟨Z1287,Z4966,Z1287,Z1287⟩,⟨Z2330,(R Z5555 u102 102),Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z6713,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4322,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5084 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z5828,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,Z6943,Z3463,Z3463⟩⟩,⟨⟨(R Z692 u30 30),Z4648,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1868 u108 108),(R Z5231 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u54 (R Z2774 u50 50) 54),Z6068,(R u54 (R Z2774 u50 50) 54),(R u54 (R Z2774 u50 50) 54)⟩,⟨Z3684,Z7131,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3915,(R Z7643 u92 92),(R u65 Z128 65)⟩,⟨(R Z1046 u17 17),(R Z4879 u72 72),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2187 106),(R (R Z5382 u86 86) u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3051 127),(R Z6477 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4170,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4993 u102 102),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2363,Z5586,Z2363,Z2363⟩,⟨(R u63 Z3265 63),Z6764,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4408,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5153,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u113 Z2624 113),Z5865,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3525,Z6992,Z3525,Z3525⟩⟩,⟨⟨(R Z719 u80 80),Z4716,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1922 u102 102),(R Z5257 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z6120,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3737,Z7329,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z7420,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z4758 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2006 104),(R Z5301 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2935,(R Z6248 u92 92),Z2935,Z2935⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4030 u72 72),(R Z7686 u92 92),(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 Z1156 88),(R (R Z4921 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2248 44),(R Z5411 u86 86),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),Z6579,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z406,(R Z4252 u84 84),Z406,Z406⟩,⟨Z1408,Z5043,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5774,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3355,(R Z6825 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u44 Z584 44),Z4512,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1808,Z5186,Z1808,Z1808⟩,⟨Z2687,(R Z5983 u92 92),Z2687,Z2687⟩,⟨Z3593,Z7035,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7568 u92 92),(R u1 Z39 1)⟩,⟨Z925,(R (R Z4791 u72 72) u86 86),Z925,Z925⟩,⟨Z2095,(R Z5327 u86 86),Z2095,Z2095⟩,⟨(R (R Z2990 u42 42) u50 50),Z6316,(R (R Z2990 u42 42) u50 50),(R (R Z2990 u42 42) u50 50)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4086 u102 102),Z7805,(R u65 Z233 65)⟩,⟨Z1247,(R Z4940 u86 86),Z1247,Z1247⟩,⟨Z2300,Z5518,Z2300,Z2300⟩,⟨Z3175,Z6659,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),(R Z4298 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1483 94),(R Z5070 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2526 113),(R Z5807 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,Z6900,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z646 79),(R Z4608 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,(R Z5208 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2743 113),Z6031,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,Z7103,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,Z7602,(R u1 Z92 1)⟩,⟨Z978,(R (R Z4840 u72 72) u102 102),Z978,Z978⟩,⟨(R u106 Z2169 106),(R (R Z5354 u86 86) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3018,Z6440,Z3018,Z3018⟩⟩,⟨⟨Z270,Z4130,Z270,Z270⟩,⟨(R u18 Z1296 18),Z4973,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2343,Z5562,Z2343,Z2343⟩,⟨(R u63 Z3239 63),Z6721,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z499,Z4348,Z499,Z499⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5093 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z5834,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,Z6962,Z3488,Z3488⟩⟩,⟨⟨(R Z696 u30 30),Z4684,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1885,(R Z5237 u84 84),Z1885,Z1885⟩,⟨Z2806,Z6080,Z2806,Z2806⟩,⟨Z3699,Z7144,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3982 u72 72) u84 84),(R Z7649 u92 92),Z158⟩,⟨Z1065,(R Z4894 u72 72),Z1065,Z1065⟩,⟨(R u44 Z2192 44),(R (R Z5387 u86 86) u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3062 127),(R Z6491 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4180,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1364,Z5016,Z1364,Z1364⟩,⟨(R Z2370 u42 42),(R Z5663 u102 102),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3270 63),(R Z6781 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4436 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u106 Z1758 106),(R Z5157 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2635 113),Z5874,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z6998,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z730 15),Z4726,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1931,(R Z5273 u84 84),Z1931,Z1931⟩,⟨(R u54 Z2860 54),Z6131,(R u54 Z2860 54),(R u54 Z2860 54)⟩,⟨Z3742,(R Z7335 u92 92),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R Z7426 u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4768 u72 72) u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R Z5306 u84 84),Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z6263,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4040 u72 72),Z7740,(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R Z4927 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2252 44),(R Z5415 u86 86),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3136 63),Z6591,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4260 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1417 u32 32),Z5049,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5778,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,Z6860,Z3375,Z3375⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4568,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1814,(R (R Z5194 u84 84) u86 86),Z1814,Z1814⟩,⟨(R Z2696 u84 84),Z5995,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3613,Z7067,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3841,(R Z7574 u92 92),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z939 u17 17),(R (R Z4797 u72 72) u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2104 u42 42),(R Z5334 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2995,Z6336,Z2995,Z2995⟩⟩,⟨⟨Z244,Z4100,Z7837,Z244⟩,⟨(R Z1260 u17 17),(R Z4946 u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2312,Z5530,Z2312,Z2312⟩,⟨(R u54 Z3194 54),Z6671,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨Z471,(R Z4304 u86 86),Z471,Z471⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5074 u86 86),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2530 113),(R Z5811 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z6923,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z658 79),(R Z4618 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1848,(R Z5220 u84 84),Z1848,Z1848⟩,⟨(R u54 Z2755 54),Z6043,(R u54 Z2755 54),(R u54 Z2755 54)⟩,⟨Z3665,(R Z7109 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7609,(R u1 Z104 1)⟩,⟨(R u18 Z985 18),(R Z4865 u72 72),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u106 Z2179 106),(R (R Z5373 u86 86) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3025 63),(R Z6453 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4138,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u18 Z1303 18),Z4978,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2348,Z5574,Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z6733,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4364,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5111,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z5856,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,Z6970,Z3495,Z3495⟩⟩,⟨⟨Z704,Z4694,Z704,Z704⟩,⟨Z1896,(R Z5243 u84 84),Z1896,Z1896⟩,⟨(R u63 Z2826 63),Z6092,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,Z7162,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z162,(R Z3992 u72 72),(R Z7656 u92 92),Z162⟩,⟨(R Z1072 u86 86),(R Z4904 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2199 44),(R Z5392 u86 86),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3079 44),Z6539,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4190 u84 84) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1387,Z5020,Z1387,Z1387⟩,⟨Z2378,Z5696,Z2378,Z2378⟩,⟨Z3319,(R Z6806 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z555 79),Z4460,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1773,(R Z5162 u102 102),Z1773,Z1773⟩,⟨Z2654,Z5938,Z2654,Z2654⟩,⟨Z3563,Z7005,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4735 u72 72) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u54 Z1941 54),(R (R Z5277 u84 84) u102 102),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6139,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3749,(R Z7342 u92 92),Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,Z7374,(R u1 Z7 1)⟩,⟨(R u79 Z748 79),(R Z4745 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R (R Z5283 u84 84) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6156,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z176,(R Z4012 u72 72),(R Z7664 u92 92),Z176⟩,⟨(R u54 Z1086 54),(R Z4912 u102 102),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2235,(R Z5404 u86 86),Z2235,Z2235⟩,⟨(R u44 Z3091 44),Z6556,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z364,(R Z4222 u84 84),Z364,Z364⟩,⟨(R Z1393 u95 95),(R Z5026 u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2387 106),(R Z5757 u102 102),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3326,Z6814,Z3326,Z3326⟩⟩,⟨⟨Z567,Z4492,Z567,Z567⟩,⟨Z1787,Z5170,Z1787,Z1787⟩,⟨(R Z2668 u50 50),Z5959,(R Z2668 u50 50),(R Z2668 u50 50)⟩,⟨Z3577,Z7013,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,Z7444,(R u65 Z30 65)⟩,⟨(R u18 Z878 18),(R (R Z4778 u72 72) u84 84),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5311 u84 84),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2958 113),Z6280,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4060 u86 86),Z7756,(R u1 Z212 1)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R Z4933 u84 84),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5486,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u127 Z3153 127),Z6608,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4278 u86 86) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u30 30),Z5055,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2478 u40 40),Z5787,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3394,Z6888,Z3394,Z3394⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨Z1821,(R (R Z5200 u84 84) u86 86),Z1821,Z1821⟩,⟨(R u54 (R u49 Z2701 49) 54),Z6008,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,⟨Z3637,Z7079,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,Z7591,(R u65 Z65 65)⟩,⟨(R Z965 u84 84),(R Z4818 u72 72),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2112 106),(R Z5339 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3005 106),Z6409,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z260,Z4114,Z260,Z260⟩,⟨Z1283,(R Z4951 u86 86),Z1283,Z1283⟩,⟨Z2326,(R Z5551 u102 102),Z2326,Z2326⟩,⟨(R u94 Z3222 94),Z6700,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z485 u42 42),Z4314,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5080 u86 86),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2535 113),Z5823,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z6937,Z3458,Z3458⟩⟩,⟨⟨Z676,Z4640,Z676,Z676⟩,⟨(R u104 Z1857 104),(R Z5227 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u54 Z2768 54),Z6063,(R u54 Z2768 54),(R u54 Z2768 54)⟩,⟨Z3675,(R Z7117 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,Z7627,(R u65 Z118 65)⟩,⟨Z1031,(R (R Z4873 u72 72) u102 102),Z1031,Z1031⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5379 u86 86),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3045 127),(R Z6463 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4156 u102 102),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u94 Z1321 94),Z4988,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2357,Z5583,Z2357,Z2357⟩,⟨(R u127 Z3258 127),Z6740,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4400,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1733 u42 42) u50 50),(R Z5148 u102 102),(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨(R u113 Z2621 113),Z5862,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R Z6978 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z715,Z4708,Z715,Z715⟩,⟨(R Z1918 u102 102),(R Z5252 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6112,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3732,Z7304,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3765,(R Z7411 u92 92),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4751 u72 72) u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z2001 u40 40),(R Z5298 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2929 49),Z6168,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4020 u72 72),(R Z7677 u92 92),(R (R Z190 u72 72) u84 84)⟩,⟨Z1142,Z4918,Z1142,Z1142⟩,⟨(R Z2240 u108 108),(R Z5408 u86 86),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6568,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4242 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1402,Z5032,Z1402,Z1402⟩,⟨Z2401,Z5762,Z2401,Z2401⟩,⟨Z3345,(R Z6820 u92 92),Z3345,Z3345⟩⟩,⟨⟨(R u44 Z580 44),Z4504,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1796,Z5182,Z1796,Z1796⟩,⟨Z2678,Z5971,Z2678,Z2678⟩,⟨Z3587,Z7026,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,Z7465,(R u1 Z36 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u50 50),(R (R Z4785 u72 72) u86 86),(R (R u18 (R Z889 u17 17) 18) u50 50),(R (R u18 (R Z889 u17 17) 18) u50 50)⟩,⟨(R u104 (R Z2081 u72 72) 104),(R Z5319 u86 86),(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨(R (R Z2986 u42 42) u50 50),(R Z6304 u92 92),(R (R Z2986 u42 42) u50 50),(R (R Z2986 u42 42) u50 50)⟩⟩,⟨⟨(R u65 Z226 65),Z4072,Z7773,(R u65 Z226 65)⟩,⟨Z1239,(R Z4937 u86 86),Z1239,Z1239⟩,⟨(R u44 Z2267 44),(R Z5512 u102 102),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u127 Z3164 127),Z6620,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4290 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1480 94),(R Z5067 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2518 49),(R Z5802 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z6893,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z632 15),(R Z4592 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1828,(R (R Z5205 u84 84) u86 86),Z1828,Z1828⟩,⟨(R u49 Z2719 49),Z6020,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,Z7098,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7597,Z88⟩,⟨(R u18 Z972 18),(R Z4823 u72 72),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2135,(R Z5348 u86 86),Z2135,Z2135⟩,⟨(R u106 Z3010 106),Z6420,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z267,(R Z4124 u84 84),Z267,Z267⟩,⟨Z1288,Z4969,Z1288,Z1288⟩,⟨Z2339,(R Z5556 u102 102),Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z6715,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4334 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5085 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z5829,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,Z6945,Z3464,Z3464⟩⟩,⟨⟨Z693,Z4676,Z693,Z693⟩,⟨Z1871,(R Z5232 u84 84),Z1871,Z1871⟩,⟨(R u54 (R Z2776 u50 50) 54),Z6071,(R u54 (R Z2776 u50 50) 54),(R u54 (R Z2776 u50 50) 54)⟩,⟨Z3686,Z7134,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3976 u72 72),(R Z7644 u92 92),(R u65 Z129 65)⟩,⟨(R Z1048 u17 17),(R Z4889 u72 72),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z5384 u86 86) u102 102),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3056 127),(R Z6480 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4172,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z4999,Z1341,Z1341⟩,⟨Z2364,(R Z5623 u102 102),Z2364,Z2364⟩,⟨(R u63 Z3266 63),(R Z6767 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4420,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1737 u42 42) u50 50),Z5154,(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨(R u113 Z2632 113),Z5868,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z6993,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z726 15),Z4718,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,(R (R Z5268 u84 84) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6121 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3738,Z7331,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,Z7422,(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R (R Z4759 u72 72) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2007 104),(R Z5302 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2940 113),Z6255,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z194,(R Z4032 u72 72),Z7733,Z194⟩,⟨(R u88 Z1158 88),(R Z4922 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2249 44),(R Z5412 u86 86),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z408 1),(R Z4254 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z5045,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5775,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R Z6826 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u44 Z585 44),(R Z4554 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1811,Z5188,Z1811,Z1811⟩,⟨Z2690,(R Z5984 u92 92),Z2690,Z2690⟩,⟨Z3594,Z7055,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7569 u92 92),(R u1 Z40 1)⟩,⟨Z926,(R (R Z4793 u72 72) u86 86),Z926,Z926⟩,⟨Z2096,(R Z5330 u86 86),Z2096,Z2096⟩,⟨(R (R Z2991 u42 42) u50 50),Z6327,(R (R Z2991 u42 42) u50 50),(R (R Z2991 u42 42) u50 50)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4088 u102 102),Z7807,(R u65 Z237 65)⟩,⟨Z1248,(R Z4942 u86 86),Z1248,Z1248⟩,⟨Z2303,Z5520,Z2303,Z2303⟩,⟨Z3177,Z6660,Z3177,Z3177⟩⟩,⟨⟨Z455,(R Z4299 u86 86),Z455,Z455⟩,⟨Z1492,(R Z5071 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z5808 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,Z6917,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z648 79),(R Z4610 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u44 Z1838 44),(R Z5212 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2744 113),Z6032,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3651,Z7104,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,Z7604,(R u1 Z100 1)⟩,⟨Z979,(R (R Z4859 u72 72) u102 102),Z979,Z979⟩,⟨(R u106 Z2170 106),(R Z5359 u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3019 63),Z6445,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z271,Z4132,Z271,Z271⟩,⟨(R u18 Z1297 18),Z4974,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2344,Z5564,Z2344,Z2344⟩,⟨(R u63 Z3240 63),Z6722,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4354,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5106 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5853,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3489,Z6965,Z3489,Z3489⟩⟩,⟨⟨(R Z697 u30 30),Z4686,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1892,(R (R Z5238 u84 84) u102 102),Z1892,Z1892⟩,⟨(R u63 Z2814 63),Z6087,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3701,Z7146,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3986 u72 72) u86 86),(R Z7651 u92 92),Z159⟩,⟨Z1069,(R Z4895 u72 72),Z1069,Z1069⟩,⟨(R u44 Z2193 44),(R (R Z5388 u86 86) u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3063 127),(R Z6492 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4184,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z5017,Z1366,Z1366⟩,⟨(R Z2371 u42 42),(R Z5675 u102 102),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3272 63),Z6784,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4448,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1761 u102 102),(R Z5159 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),Z5882,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,Z7000,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z731 15),Z4728,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u54 Z1932 54),(R Z5274 u84 84),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 Z2870 54),Z6132,(R u54 Z2870 54),(R u54 Z2870 54)⟩,⟨Z3745,(R Z7337 u92 92),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R Z7428 u92 92),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4770 u72 72) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2061 104),(R Z5307 u84 84),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2952 113),Z6264,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4046 u72 72),Z7742,(R u1 Z201 1)⟩,⟨Z1167,(R (R Z4928 u84 84) u102 102),Z1167,Z1167⟩,⟨(R u44 Z2259 44),(R Z5416 u86 86),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3137 63),Z6592,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4262 u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1420 u32 32),Z5050,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5779,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z6862,Z3378,Z3378⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4572,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1815,(R (R Z5195 u84 84) u86 86),Z1815,Z1815⟩,⟨(R Z2697 u84 84),Z5996,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3620,Z7069,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R Z7575 u92 92),(R u1 Z44 1)⟩,⟨(R Z940 u17 17),(R (R Z4804 u72 72) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2105 u42 42),(R Z5335 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2997 106),Z6340,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z247,Z4104,Z7850,Z247⟩,⟨Z1262,(R Z4947 u86 86),Z1262,Z1262⟩,⟨Z2313,Z5545,Z2313,Z2313⟩,⟨(R Z3200 u30 30),Z6672,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4306 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5075 u86 86),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2531 113),(R Z5812 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z6929,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z659 79),(R Z4620 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1850 104),(R Z5222 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u54 Z2756 54),Z6051,(R u54 Z2756 54),(R u54 Z2756 54)⟩,⟨Z3666,(R Z7110 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z113,Z3880,Z7611,Z113⟩,⟨(R u18 Z986 18),(R (R Z4868 u72 72) u102 102),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u106 Z2180 106),(R Z5374 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3031 63),(R Z6455 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4140,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1304,Z4981,Z1304,Z1304⟩,⟨Z2350,Z5576,Z2350,Z2350⟩,⟨(R u127 Z3253 127),Z6735,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z506,Z4366,Z506,Z506⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5112,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z5857,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z6972 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u94 Z705 94),Z4696,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1897,(R Z5244 u84 84),Z1897,Z1897⟩,⟨(R u127 Z2834 127),Z6099,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3725,Z7167,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z163,(R Z3994 u72 72),(R Z7657 u92 92),Z163⟩,⟨(R Z1074 u86 86),(R Z4905 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2204,(R Z5393 u86 86),Z2204,Z2204⟩,⟨(R u44 Z3085 44),Z6540,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4194 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5021 u102 102),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u106 Z2380 106),Z5704,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3320,Z6808,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z556 79),Z4464,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1782,(R Z5163 u102 102),Z1782,Z1782⟩,⟨Z2664,Z5942,Z2664,Z2664⟩,⟨Z3566,Z7006,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z737 15),(R Z4737 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1942,(R (R Z5279 u84 84) u102 102),Z1942,Z1942⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6140,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3756,Z7353,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37033 ok37033)
