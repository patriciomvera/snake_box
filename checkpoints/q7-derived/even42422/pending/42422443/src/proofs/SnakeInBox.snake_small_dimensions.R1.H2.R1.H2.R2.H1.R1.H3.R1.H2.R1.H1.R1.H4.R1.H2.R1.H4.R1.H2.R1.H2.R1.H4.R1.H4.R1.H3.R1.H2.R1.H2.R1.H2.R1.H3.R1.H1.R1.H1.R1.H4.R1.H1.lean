import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s34630 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473695) (lf 738667308461096972) (lf 90117)) (node (lf 12953329809) (lf 1080981571400237142) (lf 1098976173398753330) (lf 12953329809)) (node (lf 7046995977) (lf 9150449847353957941294) (lf 7046995977) (lf 7046995977)) (node (lf 16040943787) (lf 891817740988891178) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174032212100) (lf 3424599) (lf 891794094777892884) (lf 79174032212100)) (node (lf 92919941079177) (lf 10469212184) (lf 945866979402203210) (lf 92919941079177)) (node (lf 12470512453668770955282) (lf 9150666037728258162766) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880243) (lf 115461539381304) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 136352529055779) (lf 1098968476816965668) (lf 79724123619464)) (node (lf 12013838485) (lf 1135043453861691416) (lf 12013838485) (lf 12013838485)) (node (lf 16711950553) (lf 860280996711710732) (lf 16711950553) (lf 16711950553)) (node (lf 140754200461528) (lf 1098987173548294214) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 14698127515) (lf 1116999921246863400) (lf 882803388063301680) (lf 14698127515)) (node (lf 16980123837) (lf 9150548923247225389096) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 860278799299035172) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 7453151213295266594824) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204363) (lf 3326251) (lf 882782497342423052) (lf 1204363)) (node (lf 10773348921001831055364) (lf 702640708586242064) (lf 108858631045176) (lf 10773348921001831055364)) (node (lf 14698504331) (lf 9150449851752004452406) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 105015306240048) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476885643) (lf 3514795) (lf 9002857866071852417044) (lf 11476885643)) (node (lf 1053937981793255562) (lf 11677319192) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443400389) (lf 9298239996915272777818) (lf 16443400389) (lf 16443400389)) (node (lf 16980549875) (lf 1004410481660166204) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 107212852920344) (lf 8117513238520078680100) (lf 12013756563)) (node (lf 65424767508519) (lf 138548935098396) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718605853) (lf 945832893937762316) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 990907373118521426) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 14631067738) (lf 891816085010481200) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241712) (lf 105565330604086) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 1004411579561197604) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 747672311913824264) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 990868890815528972) (lf 10000343173)) (node (lf 96218610196615) (lf 95667175669776) (lf 134148204068920) (lf 96218610196615)) (node (lf 129757137682572) (lf 9298167921729048674362) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911023) (lf 118753631862832) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3309933) (lf 8117540251321749930004) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 864791188308672536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070428668052) (lf 1004392885984198664) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986798679) (lf 909834883244310596) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286293) (lf 131954482479128) (lf 846767993437749286) (lf 1286293)) (node (lf 66524816023593) (lf 8043744272225569259548) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 860278798225293332) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 1062968272133914712) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 1008913530592428078) (lf 990900775847247920) (lf 778273)) (node (lf 1728707) (lf 119859653066816) (lf 1728707) (lf 1728707)) (node (lf 1099008066820014244) (lf 860280998456541222) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3187075) (lf 846751500763332616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 765693304271880212) (lf 10134560903)) (node (lf 31339370061863) (lf 7896071233846752313360) (lf 9002983988851651575868) (lf 31339370061863)) (node (lf 925775) (lf 9298167925027583557696) (lf 925775) (lf 925775)) (node (lf 17181843692) (lf 891817741525762098) (lf 17181843692) (lf 17181843692))) (node (node (lf 11745222791) (lf 3506553) (lf 801730896981262372) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 1008919572671741976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798002144061472918) (lf 1004418174752014344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077785) (lf 1098986074036666436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 31337759285257) (lf 1080971123422527516) (lf 9002812842170206535722) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 131952670539816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321753) (lf 909808494965243924) (lf 6510321753) (lf 6510321753)) (node (lf 9445872513900345131196) (lf 134155384815720) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564815) (lf 1135014320964337722) (lf 129749620686896) (lf 1564815)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032807) (lf 972882534013272102) (lf 8121032807) (lf 8121032807)) (node (lf 3178773) (lf 9002920909869565952008) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 90119) (lf 3195173) (lf 738667311682322444) (lf 90119)) (node (lf 303139) (lf 1008926176385433690) (lf 945859281344233528) (lf 303139)) (node (lf 7047159817) (lf 8855401021365870575662) (lf 7047159817) (lf 7047159817)) (node (lf 9224444023324234301610) (lf 945860936517435434) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92368641532036) (lf 3391835) (lf 990873288056438804) (lf 92368641532036)) (node (lf 92919873962120) (lf 981870486713761816) (lf 1098989367538286666) (lf 92919873962120)) (node (lf 16309248211) (lf 8855419057754612645974) (lf 16309248211) (lf 16309248211)) (node (lf 9224480056519836713138) (lf 120952655151160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 9663963152) (lf 9002857874867945439268) (lf 1204243)) (node (lf 16443220133) (lf 9150341751067296202780) (lf 16443220133) (lf 16443220133)) (node (lf 51133398278171) (lf 1004400582834143244) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615707) (lf 972888583004946506) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 12214255651) (lf 1098976173398310960) (lf 14698111115)) (node (lf 1564735) (lf 9150666016837537234984) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 105014366699556) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 738665109437841416) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3211569) (lf 76972793724940) (lf 1089541)) (node (lf 1026913085091496068) (lf 1116971880478343184) (lf 990907372917112888) (lf 1026913085091496068)) (node (lf 15906463941) (lf 9150512902146787754038) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 105015977410608) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3228003) (lf 7453376399873705295892) (lf 9887580933094851559428)) (node (lf 26941189349415) (lf 13825064984) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443482329) (lf 9298276029010826690656) (lf 16443482329) (lf 16443482329)) (node (lf 16980582645) (lf 1004421476776607804) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 1597464) (lf 990882084955062308) (lf 1220629)) (node (lf 855784546461073558) (lf 7084369465202851627036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305051) (lf 1004421473555382284) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084797) (lf 1062964973599031378) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572230797) (lf 16107044899) (lf 990895278289027120) (lf 121506572230797)) (node (lf 106115624304800) (lf 123157516910646) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852630117) (lf 945860936114782244) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 882780298319101960) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 6272631656766815633428) (lf 11074117765)) (node (lf 100617059360903) (lf 113259361976336) (lf 7969885255928744820796) (lf 100617059360903)) (node (lf 5302214727) (lf 8265069192104676802624) (lf 5302214727) (lf 5302214727)) (node (lf 7584211049) (lf 12818645040) (lf 7584211049) (lf 7584211049))) (node (node (lf 5301739535) (lf 3482023) (lf 1062930883168501780) (lf 5301739535)) (node (lf 26941189333009) (lf 1080963973643681816) (lf 26941189333009) (lf 26941189333009)) (node (lf 48934106587207) (lf 122604673695752) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 972885284470063172) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910023) (lf 756694358065217564) (lf 1098969576328593446) (lf 1677910023)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 105013292957716) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 1098997064119607384) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319067) (lf 878307492667850806) (lf 111057654333488) (lf 1319067)) (node (lf 1613957) (lf 138551351017536) (lf 1613957) (lf 1613957)) (node (lf 7047274535) (lf 1004400584578973734) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 74773770469384) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 81367618945044) (lf 13355835527)) (node (lf 57728185999399) (lf 8043708236831480463376) (lf 1098981670956892220) (lf 57728185999399)) (node (lf 7583948817) (lf 8043744299713359953998) (lf 7583948817) (lf 7583948817)) (node (lf 7852679251) (lf 1004421476105519154) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175854093) (lf 3375485) (lf 945846087204601892) (lf 26939175854093)) (node (lf 12282388627) (lf 981902372551442456) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 105012488110088) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943320) (lf 1004413780866187334) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107210772) (lf 11275624488) (lf 846770195413827626) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 7084369471799921393704) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764448) (lf 972882532805312532) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9445872510601273245884) (lf 5460866824533992112136) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 2214830105) (lf 1080971125838446656) (lf 972875381952938034) (lf 2214830105)) (node (lf 4765294601) (lf 138553498501216) (lf 4765294601) (lf 4765294601)) (node (lf 8121032745) (lf 105014501376038) (lf 8121032745) (lf 8121032745)) (node (lf 3326229) (lf 9003001974662858768392) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 76969572433932) (lf 1138821)) (node (lf 1351843) (lf 1080987068958376032) (lf 1062952873400696888) (lf 1351843)) (node (lf 12175256455500754599946) (lf 9150666020136072118318) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639371844329750628) (lf 990896932791222314) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033271307) (lf 3244381) (lf 7231970434992514236436) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 1134992876326060056) (lf 1062968266563846232) (lf 10994736881380318601250)) (node (lf 8929206034056095482002) (lf 9150593984532266614870) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 14966128696) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570207763) (lf 878297594512916496) (lf 7453376408669798318116) (lf 5570207763)) (node (lf 134153036513444) (lf 102265050841116) (lf 134153036513444) (lf 134153036513444)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 111063493050442) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 12483584058) (lf 111055640920112) (lf 15944730714125)) (node (lf 516143) (lf 105564793733166) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 105014366765092) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 8117306057544056471560) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 846753702739410956) (lf 4630585349)) (node (lf 30239724199943) (lf 8264843985735028801552) (lf 990910671452045368) (lf 30239724199943)) (node (lf 15906463885) (lf 9150666024534118629430) (lf 15906463885) (lf 15906463885)) (node (lf 7449731119) (lf 122608700391472) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094371930116) (lf 3211625) (lf 9002902902068126203924) (lf 1206980094371930116)) (node (lf 61026049777679) (lf 16107044888) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443449493) (lf 107764958093380) (lf 16443449493) (lf 16443449493)) (node (lf 16980549861) (lf 1062954528037240892) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243008891927830546) (lf 107215269134360) (lf 6936741474914936373286) (lf 1243008891927830546)) (node (lf 9076653868811560468630) (lf 9297996768450533867548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 122604942589964) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558109) (lf 1098993765584724050) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 121508719730837) (lf 16644333688) (lf 891820483057057840) (lf 121508719730837)) (node (lf 1597507) (lf 105565599039546) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 990896932388569124) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 972852292208689160) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1105927) (lf 3506497) (lf 7453223277486374420500) (lf 1105927)) (node (lf 8486285992611741450374) (lf 131951059927056) (lf 9002902924058358759484) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 8043744292016778559552) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194609) (lf 134153237332016) (lf 7584194609) (lf 7584194609))) (node (node (lf 5301723143) (lf 3228021) (lf 747687701855387684) (lf 5301723143)) (node (lf 62125695688721) (lf 963875879145439256) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215052822) (lf 1004406080123928584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 990899676537126980) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 819744752848519196) (lf 7969885243834116915238) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 9298275991627431346204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 122605479067668) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 1062970465587028060) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826977) (lf 1080971125167358006) (lf 1098993765584617520) (lf 1826977)) (node (lf 127008023109831) (lf 136353267253326) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 882810541465698342) (lf 6912794663) (lf 6912794663)) (node (lf 3457287) (lf 8707709954294892953608) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1122313) (lf 3162451) (lf 990873288056373268) (lf 1122313)) (node (lf 57727649128485) (lf 8043744265628499492880) (lf 891820485338775620) (lf 57727649128485)) (node (lf 7584096273) (lf 9298122896727891165262) (lf 7584096273) (lf 7584096273)) (node (lf 8255332435) (lf 1099000916571226162) (lf 8255332435) (lf 8255332435))) (node (node (lf 2214731789) (lf 3359103) (lf 9002812838871671652388) (lf 2214731789)) (node (lf 16308920467) (lf 1008926169741606936) (lf 16308920467) (lf 16308920467)) (node (lf 66526426882073) (lf 1098983321566609416) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 1004421477447696454) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 864783498371137576) (lf 7748542331546732412970) (lf 3959660571)) (node (lf 68723839311901) (lf 8265006128515753967656) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 1004423673115541524) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 6936606350433440595976) (lf 1007711) (lf 1007711))) (node (node (lf 4362346521) (lf 981897981551394894) (lf 9002857882564526833714) (lf 4362346521)) (node (lf 7047159879) (lf 6863008546213539004462) (lf 7047159879) (lf 7047159879)) (node (lf 8255283307) (lf 1099000915765919782) (lf 8255283307) (lf 8255283307)) (node (lf 3522841) (lf 666609714423037964) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 990868890009862156) (lf 1138823)) (node (lf 1351717) (lf 1135030264486920288) (lf 990899676335603768) (lf 1351717)) (node (lf 14698537163) (lf 9297996782744185028662) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091627) (lf 1062954526829281322) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3375457) (lf 7969840197942238478356) (lf 10403029131)) (node (lf 129205167055019) (lf 981877083783626776) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564352149) (lf 9298276023513268551766) (lf 14564352149) (lf 14564352149)) (node (lf 1675407238955417700) (lf 134153237332024) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12013707411) (lf 963877532305375248) (lf 8707755005684329529380) (lf 12013707411)) (node (lf 1499191) (lf 119857237147676) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1004411577950584844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1099000918181838922) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 13087801408) (lf 6979780656) (lf 51129237020685)) (node (lf 1564847) (lf 131953073193006) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 882810541331480612) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 747672308692598792) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 8117513225325939146764) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 7600815242275805528080) (lf 120953259130936) (lf 88859811120685952419553314)) (node (lf 15906611341) (lf 9298023806540972556346) (lf 15906611341) (lf 15906611341)) (node (lf 16175194287) (lf 122609103093808) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 3178861) (lf 8117513229723985657876) (lf 86321394720901)) (node (lf 131403384971431) (lf 864786790262095896) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443285653) (lf 860264503768612872) (lf 16443285653) (lf 16443285653)) (node (lf 2023543) (lf 891820491177246788) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 119857706909720) (lf 891803990382477350) (lf 10537312403)) (node (lf 31339772715033) (lf 9298023790048298139676) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843421) (lf 1098955282677751820) (lf 1843421) (lf 1843421)) (node (lf 68727329235005) (lf 1004423677678944344) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939732) (lf 878301994572759086) (lf 107759119401008) (lf 8117414157133615939732)) (node (lf 680003) (lf 136351925076026) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1062954526426628132) (lf 15906676901) (lf 15906676901)) (node (lf 17248952513) (lf 1098953083654111240) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 8707601874500905631764) (lf 2617434119)) (node (lf 26940786663461) (lf 9150368766067990708240) (lf 8117513251714218213436) (lf 26940786663461)) (node (lf 1071978770998050958) (lf 8265123235300205346880) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541484) (lf 860290894866645042) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745239183) (lf 3252619) (lf 8707610890496253411364) (lf 11745239183)) (node (lf 62126769446929) (lf 1116998268757737496) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 891817738707189768) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 122608700686404) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 927848736091652124) (lf 882798990016774186) (lf 14429905047)) (node (lf 103916399583387) (lf 105564391079976) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 882810540257738772) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 129755190755432) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826971) (lf 927848738104918074) (lf 1098997064119550000) (lf 1826971)) (node (lf 1035945575865442498) (lf 131955757547606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781927) (lf 909832139229970470) (lf 16577781927) (lf 16577781927)) (node (lf 3260685) (lf 7969885227341442498568) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2751668233) (lf 3293523) (lf 8707664924895688933396) (lf 2751668233)) (node (lf 31339370061833) (lf 8265123208911926280208) (lf 7748542346939895201862) (lf 31339370061833)) (node (lf 50033618214931) (lf 9298140911126400680014) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 107758515421240) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 3539327) (lf 972867685371543588) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 1117015860944044056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901657) (lf 860277698176778252) (lf 8120901657) (lf 8120901657)) (node (lf 140754200477940) (lf 108858631249990) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6107389979) (lf 963862690173468712) (lf 9002920928561263624234) (lf 6107389979)) (node (lf 12685107357) (lf 8265069178910537269288) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 1062930883168428052) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 6051198663690790535176) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 1135020368882270286) (lf 8707809056576439468082) (lf 6510092321)) (node (lf 860229) (lf 9297978763947629002798) (lf 860229) (lf 860229)) (node (lf 16040960235) (lf 105014769418282) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 8117234002149041668108) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 7453223273088327909388) (lf 155653)) (node (lf 15100813457) (lf 1117010368419266646) (lf 9003074055346641010738) (lf 15100813457)) (node (lf 860249) (lf 9298023799943902789678) (lf 860249) (lf 860249)) (node (lf 16846250187) (lf 1004411579963850794) (lf 16846250187) (lf 16846250187))) (node (node (lf 756683911430455428) (lf 3490135) (lf 909808493555810324) (lf 756683911430455428)) (node (lf 92919873962120) (lf 864776894657298456) (lf 9002956974950468698186) (lf 92919873962120)) (node (lf 14698602707) (lf 9298239990318203011150) (lf 14698602707) (lf 14698602707)) (node (lf 16846315731) (lf 118760074313784) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170764) (lf 878287698908119056) (lf 7969840206738331500580) (lf 87970662170764)) (node (lf 16443138213) (lf 92369446043676) (lf 16443138213) (lf 16443138213)) (node (lf 136354476007638) (lf 765688908842614796) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056315) (lf 1099000917913403462) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 1134999476013858856) (lf 972875381952888880) (lf 12550627475)) (node (lf 139101174472861) (lf 8265123222106065813544) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 1004393987374891044) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 9002677715489687502856) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3359023) (lf 945832893065134092) (lf 1597579)) (node (lf 1315106069256880132) (lf 9663873040) (lf 972888576092618808) (lf 1315106069256880132)) (node (lf 120410416439435) (lf 9298023804341949300790) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980517101) (lf 122607492284464) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624500363) (lf 3539297) (lf 7748515297854340235284) (lf 13624500363)) (node (lf 1053944578863022218) (lf 12214255640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14161584277) (lf 9298276025712291807322) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 945860937725395004) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161240211) (lf 92369915805720) (lf 945846088681275428) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 6862972507520915324956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 1004418175020449804) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 1004423677276291154) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 14631329882) (lf 909830483788398640) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 113261912113206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 909832139095752740) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 7453250292487068925960) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 9003001976861882023948) (lf 11074084997)) (node (lf 127005338443943) (lf 100065222246416) (lf 1099008059235991608) (lf 127005338443943)) (node (lf 1062970471896088716) (lf 9298276008120105762874) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040714415) (lf 122610042732592) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3342701) (lf 9002983966861419020308) (lf 1171471)) (node (lf 1071961176664227982) (lf 927841584031383576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269451923604) (lf 1004393985495842824) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798647) (lf 1004413780731969604) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220741) (lf 136350381572120) (lf 972868784883171366) (lf 1220741)) (node (lf 66524816023577) (lf 8265105201110486532124) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 1004393986301149204) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 1062968266563772504) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 188431) (lf 1080971124630487086) (lf 108858631045168) (lf 188431)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 105014500917286) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 882780298319167496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 7453250299084138692628) (lf 11208302727)) (node (lf 26940786663433) (lf 8265006115321614434320) (lf 990895279094595644) (lf 26940786663433)) (node (lf 647185) (lf 9150666030031676768320) (lf 647185) (lf 647185)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3539321) (lf 90163711967268) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 1080977167783411736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 972882532000006152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 1098986069003329604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945329673) (lf 1116999920441557020) (lf 909820588183715882) (lf 48929945329673)) (node (lf 9224227824150620029082) (lf 136350717116456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 1004413777510744084) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345000124) (lf 1099008064269221996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826959) (lf 927848738507571264) (lf 134148204068912) (lf 1826959)) (node (lf 581701) (lf 138553095848026) (lf 581701) (lf 581701)) (node (lf 8121098345) (lf 1004421475300212774) (lf 8121098345) (lf 8121098345)) (node (lf 3227925) (lf 945830695518486536) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 9002749775282748817420) (lf 155659)) (node (lf 319523) (lf 1080983770423492698) (lf 972880879511109688) (lf 319523)) (node (lf 1663051) (lf 9150548926545760272430) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1004418177033715754) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3490139) (lf 81370840236052) (lf 1138699)) (node (lf 11342758024) (lf 1008892084880637976) (lf 990907373722501202) (lf 11342758024)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 122610311200824) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 10939924496) (lf 7305793448880598712356) (lf 1543675923)) (node (lf 16443220117) (lf 9297915703657241051164) (lf 16443220117) (lf 16443220117)) (node (lf 67626072694859) (lf 122604942196748) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 972888576562495562) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 12215148598) (lf 103358120001584) (lf 14698373275)) (node (lf 532543) (lf 9298275998224501112872) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 122606552743972) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 7453223270889304653832) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3244337) (lf 1062926485121597452) (lf 872488965)) (node (lf 1368103) (lf 6198808649475800924176) (lf 115455700910136) (lf 1368103)) (node (lf 13624713357) (lf 8265123229802647207990) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 122608163455024) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206973497100812292) (lf 3260771) (lf 7748524305053594992660) (lf 1206973497100812292)) (node (lf 26941189316623) (lf 14362001432) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836757) (lf 9298276037806919712880) (lf 14832836757) (lf 14832836757)) (node (lf 16712114405) (lf 990896933999181884) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944596496403) (lf 107214061027352) (lf 9003001990056021557284) (lf 15944596496403)) (node (lf 1107989974220161190) (lf 8855256896282189807644) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305051) (lf 1004423672578670604) (lf 15101305051) (lf 15101305051)) (node (lf 68727732019293) (lf 1062964968028889170) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914654638221) (lf 16107462768) (lf 103361072824368) (lf 103914654638221)) (node (lf 140750441922748) (lf 131953610063926) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 1004418176631062564) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 891787497708060680) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 738671705970737172) (lf 13221601413)) (node (lf 127005875364007) (lf 117657408552976) (lf 8117459208518689669180) (lf 127005875364007)) (node (lf 7449731143) (lf 8855365002464456196160) (lf 7449731143) (lf 7449731143)) (node (lf 7584210993) (lf 6980100144) (lf 7584210993) (lf 7584210993))) (node (node (lf 3154239499) (lf 3539313) (lf 1098959680724336660) (lf 3154239499)) (node (lf 62125695688745) (lf 1116992771199516696) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426781003847) (lf 860285394489851912) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 972885278027612228) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 10940022812) (lf 7969840207837843128358) (lf 3691192343)) (node (lf 33539064487979) (lf 8855446047466539712540) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 122605479002132) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180221) (lf 1099000919121363032) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319063) (lf 927848737836482614) (lf 1098989367538040880) (lf 1319063)) (node (lf 1630279) (lf 119860592590926) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 105014500982822) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 1062924286098341896) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 846758097833033748) (lf 11208417415)) (node (lf 57727112241161) (lf 8265069165716397735952) (lf 9003074060844199149628) (lf 57727112241161)) (node (lf 925793) (lf 8265105228598277226574) (lf 925793) (lf 925793)) (node (lf 7852679219) (lf 122607492726834) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973581) (lf 3391869) (lf 972867685371478052) (lf 1140973581)) (node (lf 16308953267) (lf 1008923970718318616) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348761) (lf 74773770788872) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943288) (lf 945864779774967878) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210760) (lf 11274838056) (lf 7453367404769078444074) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 9150404808059149271080) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 972858889748545556) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056887) (lf 6051162634893771505672) (lf 1056887) (lf 1056887))) (node (node (lf 4362346525) (lf 1116999922857476160) (lf 97863514652722) (lf 4362346525)) (node (lf 729159) (lf 136355548954736) (lf 729159) (lf 729159)) (node (lf 108807751488355205487820840) (lf 122606687420454) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375385) (lf 1062924286098735112) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 846753699786522636) (lf 1204357)) (node (lf 1368227) (lf 1117015863829921888) (lf 1098981670956531768) (lf 1368227)) (node (lf 12175328513094792527882) (lf 7084387493895012302902) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441600868458) (lf 1004423674591936554) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 2885804043) (lf 3277149) (lf 7305757411287486660628) (lf 2885804043)) (node (lf 10994736874783047434250) (lf 11274616856) (lf 1062970465587101788) (lf 10994736874783047434250)) (node (lf 14832836819) (lf 9298167937122211463254) (lf 14832836819) (lf 14832836819)) (node (lf 13724936103172250681444) (lf 129755190755384) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570453523) (lf 878301992559493136) (lf 7748524313849688014884) (lf 5570453523)) (node (lf 134153036513428) (lf 105563585773596) (lf 134153036513428) (lf 134153036513428)) (node (lf 8191345281055680184474) (lf 882782499154460684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 122609103339594) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 13087752250) (lf 115454224302128) (lf 33537051025429)) (node (lf 1581247) (lf 113261375242286) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 90166329278500) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 738665112659066888) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 7748542315054057996300) (lf 1409392645)) (node (lf 56628540203047) (lf 92368640737296) (lf 118754235842616) (lf 56628540203047)) (node (lf 15906611397) (lf 9298239977124063477814) (lf 15906611397) (lf 15906611397)) (node (lf 16175194347) (lf 108864469516336) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3228009) (lf 8117477200926966628372) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 16643981336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482309) (lf 122608834625599) (lf 16443482309) (lf 16443482309)) (node (lf 16980549861) (lf 1062972120223285308) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243006692703223812) (lf 113262784528408) (lf 91263223595046) (lf 1243006692703223812)) (node (lf 35737953558569) (lf 7600923335263932383260) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853149) (lf 1062954524816015372) (lf 14832853149) (lf 14832853149)) (node (lf 70926889492573) (lf 1099000918718709842) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730829) (lf 16644595832) (lf 945863679390810160) (lf 121508719730829)) (node (lf 565315) (lf 113262180548666) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1004423674189283364) (lf 6778560549) (lf 6778560549)) (node (lf 17249018081) (lf 990866690986606600) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 7748371182666264117268) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 136349106503696) (lf 8117477222917199183932) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 8265105220901695832128) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161841) (lf 134148203995184) (lf 7584161841) (lf 7584161841))) (node (node (lf 5301985295) (lf 3277173) (lf 6936723459416915230756) (lf 5301985295)) (node (lf 35737416572945) (lf 981890277923356696) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441748167) (lf 882810539452432392) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 1004423676336767044) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 878301993364799516) (lf 972868785957175334) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 95668786282536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 846758098034458644) (lf 778327) (lf 778327)) (node (lf 141304224653501) (lf 1062972122370768988) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269911) (lf 1116999922186387510) (lf 990910671452045360) (lf 1269911)) (node (lf 118211393151111) (lf 138552290541646) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 882796792805621798) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 7305793433487435923464) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1677795335) (lf 3195219) (lf 81370840170516) (lf 1677795335)) (node (lf 31338833158153) (lf 8265105194513416765456) (lf 972885278631592004) (lf 31338833158153)) (node (lf 1513271053890732048) (lf 8265123242996786741326) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8255332403) (lf 105015977410616) (lf 8255332403) (lf 8255332403))) (node (node (lf 3288473613) (lf 3383707) (lf 846766893926121508) (lf 3288473613)) (node (lf 133603213631667) (lf 1117012562409111576) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120967257) (lf 1099000913752653832) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955257345633878072) (lf 990900776048754758) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107144219) (lf 878307491728326696) (lf 7969903260431649685546) (lf 6107144219)) (node (lf 12953559227) (lf 8855301938875533361192) (lf 12953559227) (lf 12953559227)) (node (lf 876645) (lf 81370840555540) (lf 876645) (lf 876645)) (node (lf 974943) (lf 7748263089678137262088) (lf 974943) (lf 974943))) (node (node (lf 6509830169) (lf 1008919577168183374) (lf 9002893911361545863218) (lf 6509830169)) (node (lf 5973270537) (lf 7084369475098456277038) (lf 5973270537) (lf 5973270537)) (node (lf 7315742795) (lf 105014769352746) (lf 7315742795) (lf 7315742795)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 76972793659404) (lf 1204359)) (node (lf 1315073083908046852) (lf 1117024657037197347) (lf 107759119401016) (lf 1315073083908046852)) (node (lf 15772278987) (lf 7600923349557583544374) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 1062972119015325738) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476770955) (lf 3408225) (lf 8117414150532183326740) (lf 11476770955)) (node (lf 129205167022219) (lf 1008898681950502936) (lf 129205167022219) (lf 129205167022219)) (node (lf 14832787653) (lf 8855446081551400173658) (lf 14832787653) (lf 14832787653)) (node (lf 1675407239156768868) (lf 134155384815672) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 14161191059) (lf 981891930814890000) (lf 7748542328248197529636) (lf 14161191059)) (node (lf 31339772796967) (lf 123155772080156) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 909832137485139980) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 972892981051457618) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 13825761358) (lf 129749620293680) (lf 51131384569877)) (node (lf 1581121) (lf 136351119769646) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 882795693293994020) (lf 1597603) (lf 1597603)) (node (lf 8658067521) (lf 7231871349203642138632) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 945832894541742092) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 8264898028930557345808) (lf 1062970465587003448) (lf 88859811084653856798556166)) (node (lf 129757137682628) (lf 7896134307331279798330) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040943823) (lf 115461539381296) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 3195245) (lf 945837292588253204) (lf 9731940485)) (node (lf 131403384971407) (lf 963865983540641816) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269854691524) (lf 1004379691844468744) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147479) (lf 891820484734795844) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 119859854393368) (lf 972868784883105830) (lf 10537312403)) (node (lf 66524279136297) (lf 8043708243428550230044) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980386013) (lf 1099000914021089292) (lf 16980386013) (lf 16980386013)) (node (lf 68726792364093) (lf 118760074444888) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939724) (lf 878304193596047406) (lf 1062957271447273520) (lf 8117414157133615939724)) (node (lf 1614019) (lf 138550948364346) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1062972118612672548) (lf 16443547845) (lf 16443547845)) (node (lf 17248821441) (lf 7231925392399170682888) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 9002749779680795328532) (lf 4765048839)) (node (lf 31338833174565) (lf 7084369458605781860368) (lf 8117540273311982485564) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 9298140903429819285568) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175186156) (lf 1004406082942500914) (lf 16175186156) (lf 16175186156))) (node (node (lf 13892722831) (lf 3375481) (lf 765702099828031524) (lf 13892722831)) (node (lf 11216124826914795094032) (lf 1135012667535654936) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 1004411577682149384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 1062957277017636932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870385950048390) (lf 963877533110681628) (lf 909820588183650346) (lf 963870385950048390)) (node (lf 138001394393259) (lf 113260972589096) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 882786897200971796) (lf 1827031) (lf 1827031)) (node (lf 139104664395965) (lf 129749620686943) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237135) (lf 963877535123947578) (lf 120953259130928) (lf 1237135)) (node (lf 963883583311200390) (lf 136353804124246) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15503777959) (lf 1004413778718703654) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 891787499989942280) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92918464454791) (lf 3342675) (lf 9002812830075578630164) (lf 92918464454791)) (node (lf 57728186064937) (lf 8855446040869469945872) (lf 972886378143219782) (lf 57728186064937)) (node (lf 12470512453668972421186) (lf 8855446074954330406990) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846332147) (lf 122608700391480) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417976457) (lf 107212852977692) (lf 990882084149461028) (lf 88520417976457)) (node (lf 12685041829) (lf 1135030259721961496) (lf 12685041829) (lf 12685041829)) (node (lf 15101272279) (lf 1004392886252634124) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315284696) (lf 122608834904134) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537361555) (lf 1008898686447255592) (lf 990885383489945642) (lf 10537361555)) (node (lf 16980091067) (lf 8855364989270316662824) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 1062972117538930708) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 666607514862911496) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 981902379597906006) (lf 9002983983354093436978) (lf 10805813393)) (node (lf 565257) (lf 9297996778346138517550) (lf 565257) (lf 565257)) (node (lf 16846266603) (lf 860290894329774122) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 666609717644263436) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 7748371178268217606156) (lf 286725)) (node (lf 15101075617) (lf 1135024766928781398) (lf 882808885621522488) (lf 15101075617)) (node (lf 729097) (lf 8855364992568851546158) (lf 729097) (lf 729097)) (node (lf 16846250155) (lf 909832139498405930) (lf 16846250155) (lf 16846250155))) (node (node (lf 92368171745412) (lf 3539287) (lf 945837291111645204) (lf 92368171745412)) (node (lf 11342758052) (lf 927827290380009496) (lf 990902975675990090) (lf 11342758052)) (node (lf 16309215443) (lf 9298276019115222040654) (lf 16309215443) (lf 16309215443)) (node (lf 16846315699) (lf 122610042732600) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170760) (lf 756694357259911184) (lf 846766896878944292) (lf 87970662170760)) (node (lf 16443138197) (lf 6862945485923151052828) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 1004396184787566604) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 945866978798223434) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111123) (lf 11678277678) (lf 97863514603568) (lf 14698111123)) (node (lf 16980091037) (lf 8855446054063609479208) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 860280998322323492) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 6125057697579801018376) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597587) (lf 3457327) (lf 972854491232010252) (lf 1597587)) (node (lf 11342749829) (lf 819734300642705424) (lf 990902974870536248) (lf 11342749829)) (node (lf 8634058124478159274122) (lf 8265069186607118663734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484325) (lf 12818251824) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 8117450179329202356244) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 12482723864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400341) (lf 9150666047623862812768) (lf 16443400341) (lf 16443400341)) (node (lf 2007283) (lf 1004418178241675324) (lf 2007283) (lf 2007283))) (node (node (lf 14161436819) (lf 107213658325016) (lf 9002956954059747770404) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 8264925057125391384604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067610) (lf 972882532268441612) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2072701) (lf 115455701016658) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 15033720928) (lf 945859281344233520) (lf 85837127663780156267462668)) (node (lf 96718788228421268288176160) (lf 117659958689846) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047258181) (lf 1004413778584485924) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 74770549178376) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 1062926485121990668) (lf 13221568645)) (node (lf 100616656707719) (lf 102264245534736) (lf 8117450201319434911804) (lf 100616656707719)) (node (lf 129757137633420) (lf 7896134310629814681664) (lf 129757137633420) (lf 129757137633420)) (node (lf 8855513644349823500462) (lf 120959097602096) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 3285391) (lf 990873288862040084) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 981884780365135896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854576788) (lf 860280996443275272) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986667575) (lf 945863680263340100) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 136352529055768) (lf 91266444886054) (lf 1237015)) (node (lf 66524279021593) (lf 9150548916650155622428) (lf 66524279021593) (lf 66524279021593)) (node (lf 2072797) (lf 860280997248581652) (lf 2072797) (lf 2072797)) (node (lf 114852675792886373586534460) (lf 1062972122102333528) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778263) (lf 1135014320159031342) (lf 1062958370958917680) (lf 778263)) (node (lf 1459221259480481796) (lf 131954281152576) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449944167) (lf 122606686961702) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 891787497708126216) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 8117333085738890510356) (lf 13355786375)) (node (lf 57727649128487) (lf 9150449830861283524624) (lf 9003002003250161090620) (lf 57727649128487)) (node (lf 7584096335) (lf 9298239982621621616704) (lf 7584096335) (lf 7584096335)) (node (lf 7986913395) (lf 1004418177570586674) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892968591) (lf 3187075) (lf 846766893926055972) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 1117005965339246616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 1004421473286946824) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 1099000917779185732) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846101) (lf 1135014318951071772) (lf 972870983906426922) (lf 48932092846101)) (node (lf 9224227824150619963546) (lf 138549740404776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345474265) (lf 945837291984273428) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872513899808129212) (lf 1099008059235991647) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627507527822) (lf 1008913531800387648) (lf 1099008059235991600) (lf 8191210140627507527822)) (node (lf 5973270597) (lf 131956428636256) (lf 5973270597) (lf 5973270597)) (node (lf 66528037642281) (lf 990896932522786854) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277077) (lf 972852293282758664) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 7748398199865981878284) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1117012567442522202) (lf 990895278289027128) (lf 352291)) (node (lf 58829979639883) (lf 8855446057362144362542) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 972882534281707562) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1006739467) (lf 3178845) (lf 1062930883168108564) (lf 1006739467)) (node (lf 11342741640) (lf 1080949679992307736) (lf 9003002015344788996178) (lf 11342741640)) (node (lf 16309182611) (lf 9298140915524447191126) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867123) (lf 12818645048) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1812111379) (lf 9664225296) (lf 882795693897973796) (lf 1812111379)) (node (lf 16443023509) (lf 95667980976156) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825608357357961242) (lf 860290892316508172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 1004421477716131914) (lf 8255332443) (lf 8255332443))) (node (node (lf 8043618171440365453450) (lf 12214362166) (lf 107756703383600) (lf 8043618171440365453450)) (node (lf 516155) (lf 100067235512366) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 860285396368900132) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 7748371176069194350600) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 1098955282677432332) (lf 1409359877)) (node (lf 30239724216359) (lf 85771570872336) (lf 1062964968028782648) (lf 30239724216359)) (node (lf 15906611403) (lf 8855446061760190873654) (lf 15906611403) (lf 15906611403)) (node (lf 7449960495) (lf 107764957872176) (lf 7449960495) (lf 7449960495))) (node (node (lf 1206980094371930122) (lf 3309923) (lf 8117459186528457113620) (lf 1206980094371930122)) (node (lf 61026184060967) (lf 14630469656) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443449541) (lf 122606687084582) (lf 16443449541) (lf 16443449541)) (node (lf 16712114405) (lf 1004423675799896124) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944596496389) (lf 107214597963800) (lf 1062939679261524004) (lf 15944596496389)) (node (lf 1107989974220161174) (lf 9150404801462079504412) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103322218715) (lf 105012756545548) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019261) (lf 1062972121699680338) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 103914386137229) (lf 16107044931) (lf 1062952873400696880) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 136351656640566) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693605) (lf 972882533879054372) (lf 7315693605) (lf 7315693605)) (node (lf 17249050849) (lf 909801896485978120) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 738671706507608084) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 119856431841296) (lf 891816087292264508) (lf 6715398561535624495238)) (node (lf 61028197556295) (lf 9150512907644345892928) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194665) (lf 129755190755376) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301723147) (lf 3539315) (lf 9003074038853966594068) (lf 5301723147)) (node (lf 35737416622097) (lf 1135007169977434136) (lf 35737416622097) (lf 35737416622097)) (node (lf 47834326425623) (lf 1004400582565707784) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 1004421477313478724) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 13087506460) (lf 8117414160427787976742) (lf 5838675991)) (node (lf 32439015923739) (lf 9150593952646429409308) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1004400583371014164) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 120953259155548) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319055) (lf 963877534855512118) (lf 972892974139195440) (lf 1319055)) (node (lf 5839118407) (lf 123159127523406) (lf 5839118407) (lf 5839118407)) (node (lf 7449927719) (lf 122606687027238) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 7231970428395444469768) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3260753) (lf 882786895388868628) (lf 13355901063)) (node (lf 31339370061861) (lf 8855364976076177129488) (lf 7748524331441874059332) (lf 31339370061861)) (node (lf 794641) (lf 8855401038958056620110) (lf 794641) (lf 794641)) (node (lf 7986896979) (lf 1062972119552196658) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175837705) (lf 3416479) (lf 90166933192740) (lf 26939175837705)) (node (lf 12550824083) (lf 1080981565829988376) (lf 12550824083) (lf 12550824083)) (node (lf 8120901719) (lf 122604674154504) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 1004418178912763974) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 13087604776) (lf 8707746001783609655338) (lf 1269787)) (node (lf 68723839311931) (lf 7084387486198430908456) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 1004421474092253204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 630578717843881992) (lf 1056863) (lf 1056863))) (node (node (lf 6509830173) (lf 1135012670153392192) (lf 1098976173398360114) (lf 6509830173)) (node (lf 860231) (lf 138554572243056) (lf 860231) (lf 860231)) (node (lf 1925227) (lf 1062954526560845862) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 6051198665889813790732) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 882782497342357516) (lf 1335429)) (node (lf 1400995) (lf 1117015865977405536) (lf 891820483057057848) (lf 1400995)) (node (lf 12175328519691862294538) (lf 8855274924974350483510) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441399517284) (lf 105014769811498) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5033517067) (lf 3293533) (lf 7453331363877431509012) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 819747494782369816) (lf 1098999263142936668) (lf 10994736881380117200906)) (node (lf 14564352197) (lf 9150666042126304673878) (lf 14564352197) (lf 14564352197)) (node (lf 1675407239156768882) (lf 129749620613176) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 8117459195324550135844) (lf 10134659219)) (node (lf 134152365310100) (lf 113260167282716) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956933029675162) (lf 1004410478438940684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1062960569982378058) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 12886237248) (lf 118753161838640) (lf 18143888187405)) (node (lf 1564859) (lf 117659421818926) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 122606552809508) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 8707601867903835865096) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3309875) (lf 8117477196528920117260) (lf 2483134469)) (node (lf 56628003266567) (lf 6420223621556246741008) (lf 1062968266563715128) (lf 56628003266567)) (node (lf 14832672909) (lf 9298276005921082507318) (lf 14832672909) (lf 14832672909)) (node (lf 16175194343) (lf 122608834625584) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 3260777) (lf 909808495569223700) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 16912449560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832672917) (lf 118760074371160) (lf 14832672917) (lf 14832672917)) (node (lf 2072821) (lf 1098983325056270396) (lf 2072821) (lf 2072821))) (node (node (lf 1243008891726479364) (lf 117658683621400) (lf 846767993437683750) (lf 1243008891726479364)) (node (lf 35737953558553) (lf 8043645193033766928412) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 1062926485121916940) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 990910678095855704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6936696433977169445004) (lf 16912769148) (lf 972885277557686320) (lf 6936696433977169445004)) (node (lf 581699) (lf 123157785346106) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 105014367158308) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 74773770403848) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 8117306064141126238228) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 138548129792016) (lf 909830485801779260) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 8855401031261475225664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225898279995991999184944) (lf 134155384815664) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9731956875) (lf 3309941) (lf 7969741127546529169444) (lf 9731956875)) (node (lf 62126769446953) (lf 1008911876090232856) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 882780300131205128) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 107764958167108) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 878304192388087836) (lf 93462246850602) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 100066832859176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 860290892853379092) (lf 778319) (lf 778319)) (node (lf 141304224522429) (lf 1098999263142862940) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269903) (lf 1135007172595253302) (lf 118754235842608) (lf 1269903)) (node (lf 127007486173319) (lf 119861129461846) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911015) (lf 1004410480183771174) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 7969876220142187741192) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1677860873) (lf 3227987) (lf 1098959680723877908) (lf 1677860873)) (node (lf 57728185999397) (lf 8855401004873196158992) (lf 990899677141106756) (lf 57728185999397)) (node (lf 1728595) (lf 8855419053356566134862) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 122608163455032) (lf 7718199347) (lf 7718199347))) (node (node (lf 3288473609) (lf 3441023) (lf 909817289648832548) (lf 3288473609)) (node (lf 133602945163411) (lf 1135026961187029016) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288921) (lf 860268902083624972) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283609) (lf 1004423676470984774) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959644171) (lf 927833893154439208) (lf 909820590197129258) (lf 3959644171)) (node (lf 106115557187741) (lf 9150449844055423057960) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 122605479460884) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 8117197971152999383048) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 1008919579315667022) (lf 9002902918560800620594) (lf 4362346513)) (node (lf 7047012361) (lf 8264961095818015064110) (lf 7047012361) (lf 7047012361)) (node (lf 7315742763) (lf 122606955397162) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 7748299120674179547148) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 9002812825677532119052) (lf 1335431)) (node (lf 1315106069458231330) (lf 1135043453861691459) (lf 1062957271447273528) (lf 1315106069458231330)) (node (lf 13893197963) (lf 8265006136212335362102) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 1098983323848310826) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624254603) (lf 3440993) (lf 846758100785922068) (lf 13624254603)) (node (lf 837765199679471754) (lf 1080956277062172696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443482323) (lf 9150593986731289870426) (lf 16443482323) (lf 16443482323)) (node (lf 16712114419) (lf 882810542942093372) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 8117477209723059650596) (lf 12013723795)) (node (lf 31339772796951) (lf 131951865233436) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057755) (lf 909804096918732812) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 972892974609006674) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 13826023502) (lf 134148203675696) (lf 51131384569869)) (node (lf 35738222010417) (lf 138550143057966) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 1004410480049553444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 7305658325498614562824) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 9002956940865608237068) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 8855193839290336739344) (lf 1098999263142838328) (lf 88859811120682653817520134)) (node (lf 120959836651660) (lf 8855419042361449857082) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943791) (lf 122609640030256) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279629) (lf 3244397) (lf 8707809040083765051412) (lf 10537279629)) (node (lf 855780147877691534) (lf 1008901980485435416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990910679371776148) (lf 1004384089891045384) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121147447) (lf 1004411581708681284) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 123156241842200) (lf 91266444820518) (lf 1220755)) (node (lf 66524279136281) (lf 8265069172313467502620) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304989) (lf 860277698713649172) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419804) (lf 118754235899992) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414155484147122316) (lf 878307492130979886) (lf 1098986069003108400) (lf 8117414155484147122316)) (node (lf 1630403) (lf 113262583201856) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1098983323445657636) (lf 16443547813) (lf 16443547813)) (node (lf 9482761497348356702400) (lf 7305712368694143107080) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 79187223900077411688054791) (lf 3293509) (lf 747678905762365460) (lf 79187223900077411688054791)) (node (lf 22542605918217) (lf 9150404794865009737744) (lf 972880880585080892) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 8855446067257749012544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 882810542271004722) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 3424633) (lf 7453250307880231714852) (lf 11745222795)) (node (lf 11216124835161333628944) (lf 963883575726948376) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8191327264458147414166) (lf 909832137216704520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393785) (lf 1062957271447494724) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759301653) (lf 981891931620196380) (lf 972870983906361386) (lf 31337759301653)) (node (lf 138001260109995) (lf 117659019165736) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 1004410478975811604) (lf 1827023) (lf 1827023)) (node (lf 139104127525053) (lf 129757338239080) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564823) (lf 981891933633462330) (lf 1062970465587003440) (lf 1564823)) (node (lf 1035941177349128326) (lf 123159932829786) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720617126) (lf 945860936248999974) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326221) (lf 8117477194329896861704) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 846758097833099284) (lf 92918464454789)) (node (lf 57727649128457) (lf 9150593946049359642640) (lf 990900776652734534) (lf 57727649128457)) (node (lf 12470404365078690807826) (lf 9150593980134220103758) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662547) (lf 108864469516344) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 107214597963811) (lf 90166933258276) (lf 720655664502898824)) (node (lf 12685041813) (lf 1117024657037197336) (lf 12685041813) (lf 12685041813)) (node (lf 16711885015) (lf 860278797688422412) (lf 16711885015) (lf 16711885015)) (node (lf 136905708437720) (lf 1062958376529264710) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10537361547) (lf 1080956280485314600) (lf 1062942977796407338) (lf 10537361547)) (node (lf 139100906021021) (lf 9150512894450206359592) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 1098959680724262932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 666607515399782408) (lf 2105567) (lf 2105567))) (node (node (lf 12953329821) (lf 1008923975214694486) (lf 9003001997752602951730) (lf 12953329821)) (node (lf 7047159877) (lf 7896071250339426730030) (lf 7047159877) (lf 7047159877)) (node (lf 15906726091) (lf 882810541734133802) (lf 15906726091) (lf 15906726091)) (node (lf 3408159) (lf 9002677717688710758412) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 8117306059743079727116) (lf 548869)) (node (lf 1008911880453062800) (lf 1008926174237950042) (lf 909830483788398648) (lf 1008911880453062800)) (node (lf 860169) (lf 8265105211006091182126) (lf 860169) (lf 860169)) (node (lf 15772246187) (lf 1004413778987139114) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368641532038) (lf 3359067) (lf 972858889278521364) (lf 92368641532038)) (node (lf 92919873962120) (lf 963856087935844376) (lf 9003002010946742485066) (lf 92919873962120)) (node (lf 14430134419) (lf 8265123247394833252438) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 120959097602104) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662154376) (lf 878294295977984016) (lf 8707709969688055742500) (lf 87970662154376)) (node (lf 12684927125) (lf 7084306414808068325404) (lf 12684927125) (lf 12684927125)) (node (lf 51133398278219) (lf 105012756086796) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 1004418179181199434) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 13087653934) (lf 1062947375842476080) (lf 12550627467)) (node (lf 1135012671898730652) (lf 9150593959243499175976) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 1004396186398179364) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 738665108900970504) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 990868890009927692) (lf 7158066364012550996100)) (node (lf 15369314469) (lf 864770297587499024) (lf 972892974139195448) (lf 15369314469)) (node (lf 14832722117) (lf 8855364996966898057270) (lf 14832722117) (lf 14832722117)) (node (lf 1135039063399416036) (lf 14965735472) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3195235) (lf 9002893894868871446548) (lf 1155085)) (node (lf 1433647) (lf 12885426200) (lf 1433647) (lf 1433647)) (node (lf 14832836805) (lf 9298240000213807661152) (lf 14832836805) (lf 14832836805)) (node (lf 16980582645) (lf 972882535489667132) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 1335320) (lf 972867686445547556) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 9297942725255005323292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567305453124927516) (lf 972854491702034444) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727732084845) (lf 122609640210514) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186381) (lf 15033983072) (lf 972880879511109680) (lf 103914386186381)) (node (lf 96718788228421268019740704) (lf 119858981978166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258149) (lf 945846087204724772) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 846751500763267080) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 1098955282677825548) (lf 10000375941)) (node (lf 127005875314855) (lf 105562780467216) (lf 882808888037507132) (lf 127005875314855)) (node (lf 1695823) (lf 8043708263219759530048) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 122610311200816) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 3441009) (lf 9003001981259928535060) (lf 3154255887)) (node (lf 35737416622121) (lf 1008906378532012056) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 105012487651336) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 1004418178778546244) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910035) (lf 138551552344088) (lf 1062940778772758566) (lf 1677910035)) (node (lf 11511308769138242404392) (lf 8855419025868775440412) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810589) (lf 1004396185324437524) (lf 1810589) (lf 1810589)) (node (lf 139105067245805) (lf 1098997069152944216) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614215221262) (lf 864791194952532022) (lf 972888576092618800) (lf 86441664369572614215221262)) (node (lf 1876165) (lf 136352327729216) (lf 1876165) (lf 1876165)) (node (lf 7047274567) (lf 860285396503117862) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 972852292208754696) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 9002776801278559600660) (lf 11208351879)) (node (lf 31338833174537) (lf 7896134284241535614992) (lf 1062952873401057340) (lf 31338833174537)) (node (lf 6510206993) (lf 9298276011418640646208) (lf 6510206993) (lf 6510206993)) (node (lf 8255348851) (lf 972882534818578482) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187857) (lf 3219847) (lf 882795691481890852) (lf 1187857)) (node (lf 12550856883) (lf 1135020364117164056) (lf 12550856883) (lf 12550856883)) (node (lf 6510288983) (lf 1004423672310235144) (lf 6510288983) (lf 6510288983)) (node (lf 66527500640313) (lf 909835989198389318) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48932092846089) (lf 11274616867) (lf 990885382684344362) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 8264925063722461151272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564942040) (lf 1004418175557320724) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9335178535360133824700) (lf 1099008066416705644) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 1080969474624847936) (lf 846774590507515954) (lf 1318945)) (node (lf 7047012421) (lf 136354475212896) (lf 7047012421) (lf 7047012421)) (node (lf 7584161833) (lf 1004423674323501094) (lf 7584161833) (lf 7584161833)) (node (lf 3293461) (lf 990866691792273416) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 9002776796880513089548) (lf 1106053)) (node (lf 417827) (lf 1135026965952036954) (lf 103361072824376) (lf 417827)) (node (lf 12175328519692063694914) (lf 9150593962542034059310) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 1004421475568648234) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3195229) (lf 1098959680723943444) (lf 2885787659)) (node (lf 1400875) (lf 1116978477548142616) (lf 1098993765584797778) (lf 1400875)) (node (lf 133605092909203) (lf 8855446079352376918102) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867109) (lf 6980100152) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422724115) (lf 13087408144) (lf 8707745998485074772004) (lf 3422724115)) (node (lf 103366039732372) (lf 100066027552796) (lf 103366039732372) (lf 103366039732372)) (node (lf 104576584825608357357895706) (lf 1004406080392364044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 990902975072010314) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 13087719478) (lf 108856349229104) (lf 1286173)) (node (lf 516151) (lf 102266258800686) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1004400584444756004) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 7969732104954111623176) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483101701) (lf 3195187) (lf 7969840193544191967244) (lf 2483101701)) (node (lf 25841275035655) (lf 7600761199080276983824) (lf 1098993765584617528) (lf 25841275035655)) (node (lf 14832722061) (lf 9150593966940080570422) (lf 14832722061) (lf 14832722061)) (node (lf 7449927727) (lf 107758515421232) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206980094170578948) (lf 3342691) (lf 891794097059708948) (lf 1206980094170578948)) (node (lf 61026049810447) (lf 15033171992) (lf 61026049810447) (lf 61026049810447)) (node (lf 14564237461) (lf 105014501302310) (lf 14564237461) (lf 14564237461)) (node (lf 2040053) (lf 105015977771068) (lf 2040053) (lf 2040053))) (node (node (lf 10182728842672787832836) (lf 107214866432024) (lf 9003074047650059616292) (lf 10182728842672787832836)) (node (lf 1107989974220062870) (lf 9297978754052024352796) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810651) (lf 76972794044428) (lf 1810651) (lf 1810651)) (node (lf 70926889558125) (lf 1098993770618060882) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572181645) (lf 16107724912) (lf 1098981670956531760) (lf 121506572181645)) (node (lf 140750441922720) (lf 138550679928886) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852564549) (lf 1004421475165995044) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 945830694041813000) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 7305649324896429572116) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 123154966773776) (lf 8707755018878469062716) (lf 8486322024707362447522)) (node (lf 43435743043599) (lf 9298086860234290741312) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695729) (lf 129757338239024) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154239495) (lf 3178869) (lf 747687701318516772) (lf 3154239495)) (node (lf 62126769446959) (lf 927847081589604376) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 105012487716872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 990899682979577924) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 878297595318222876) (lf 846767996390572070) (lf 5838921751)) (node (lf 67623924949035) (lf 9298239962830412316700) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 105013293023252) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 122610311299164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564833) (lf 981891933365026870) (lf 115455700910128) (lf 1564833)) (node (lf 47834057990151) (lf 131955220676686) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798663) (lf 860290894061338662) (lf 7986798663) (lf 7986798663)) (node (lf 3326211) (lf 846751503716155400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 972858889278455828) (lf 13356032135)) (node (lf 26940786647049) (lf 9150512881256066826256) (lf 7969885260326791331908) (lf 26940786647049)) (node (lf 925713) (lf 9150548944137946316878) (lf 925713) (lf 925713)) (node (lf 7986896947) (lf 1098983324385181746) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957193) (lf 3539325) (lf 1098968476816900132) (lf 1140957193)) (node (lf 16308986035) (lf 1117010363385823256) (lf 16308986035) (lf 16308986035)) (node (lf 5973401625) (lf 1062954524547579912) (lf 5973401625) (lf 5973401625)) (node (lf 113643491687329514818043960) (lf 972886383981690950) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946378259) (lf 783718705078321192) (lf 8707755008982864412714) (lf 1946378259)) (node (lf 68723570860061) (lf 9297996775047603634216) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 990873288056496148) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007735) (lf 630578718380752904) (lf 1007735) (lf 1007735))) (node (node (lf 2214797329) (lf 1135012667535679552) (lf 7969840214434912895026) (lf 2214797329)) (node (lf 581641) (lf 138555109113976) (lf 581641) (lf 581641)) (node (lf 7449976939) (lf 1098983323579875366) (lf 7449976939) (lf 7449976939)) (node (lf 3490073) (lf 666609713886167052) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 972854491231944716) (lf 1597573)) (node (lf 1466531) (lf 1135030262339436640) (lf 972885277557686328) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 9150422830154240180278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639378441600868452) (lf 122606955855914) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9597722763) (lf 3318163) (lf 7748479269057321205780) (lf 9597722763)) (node (lf 102816082649227) (lf 864783491727163416) (lf 1099008059235991656) (lf 102816082649227)) (node (lf 16443449555) (lf 9298239994716249522262) (lf 16443449555) (lf 16443449555)) (node (lf 1675405039932162148) (lf 129757338239032) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10403094675) (lf 927848735286345744) (lf 891802893152731172) (lf 10403094675)) (node (lf 134153036398740) (lf 117658213859356) (lf 134153036398740) (lf 134153036398740)) (node (lf 9224371956933029609626) (lf 891817738975625228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 1098989367538212938) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 12885450816) (lf 120952453529648) (lf 33537050976269)) (node (lf 1564855) (lf 123156980039726) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 860290893927120932) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 747672308155727880) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3326259) (lf 9002920912068589207564) (lf 4630618117)) (node (lf 56628540137479) (lf 7084306408210998558736) (lf 1098997064119550008) (lf 56628540137479)) (node (lf 15906414733) (lf 9150449853951027707962) (lf 15906414733) (lf 15906414733)) (node (lf 16175194319) (lf 111063492804656) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 3309929) (lf 9002920916466635718676) (lf 10537246859)) (node (lf 96218744414351) (lf 819750793317302296) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482261) (lf 12818645087) (lf 16443482261) (lf 16443482261)) (node (lf 2007269) (lf 1099000917242314812) (lf 2007269) (lf 2007269))) (node (node (lf 1243008891927830532) (lf 117660831105048) (lf 882796790993518630) (lf 1243008891927830532)) (node (lf 66524816023607) (lf 8265006121918684200988) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 1098983321835044876) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366077) (lf 990910671653404760) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117288054694580748428) (lf 16913031292) (lf 990899676335603760) (lf 8117288054694580748428)) (node (lf 614467) (lf 131953878499386) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 90166933577764) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 1062924286098276360) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 738671709728833556) (lf 2617368583)) (node (lf 1384489) (lf 7895990169053459496976) (lf 7969939299124273365052) (lf 1384489)) (node (lf 999912930287337614) (lf 9150548936441364922432) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 105015306289202) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956871) (lf 3342709) (lf 747687705076613156) (lf 9731956871)) (node (lf 62125695639569) (lf 1080969471201902616) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 1004410478170505224) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 107759119622212) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 864780749122306076) (lf 846770192460939306) (lf 14429642887)) (node (lf 103916399648939) (lf 102265856147496) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 1004406080929234964) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 1099000919389798492) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564827) (lf 1135014320695902262) (lf 1062968266563715120) (lf 1564827)) (node (lf 127008023044231) (lf 123159664394326) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 1004411579695415334) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 882780300735184904) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2751602697) (lf 3277139) (lf 8117369114535909539860) (lf 2751602697)) (node (lf 57727112224777) (lf 9150548910053085855760) (lf 1062957271447568452) (lf 57727112224777)) (node (lf 63228026216531) (lf 9150566958536455831630) (lf 63228026216531) (lf 63228026216531)) (node (lf 111830139851395719213236274) (lf 107764957872184) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 82208726765350394861289480) (lf 3506559) (lf 945846087204667428) (lf 82208726765350394861289480)) (node (lf 133603213598867) (lf 1080987063388209176) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769369) (lf 1004384090159480844) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284696) (lf 108864469794886) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6107127819) (lf 927848736896958504) (lf 8707773023381373927466) (lf 6107127819)) (node (lf 139101174472891) (lf 9298023796645367906344) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 1062954525352886292) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 9002641686692668473352) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 1080977173353726030) (lf 9002920932959310135346) (lf 6509830161)) (node (lf 729157) (lf 9150404811357684154414) (lf 729157) (lf 729157)) (node (lf 7181262891) (lf 860285396771553322) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 7969660049559096819724) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 846753699786588172) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1135043458626453624) (lf 972886377069330488) (lf 10773348921001831055364)) (node (lf 15772377291) (lf 8855301946572114755638) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091621) (lf 1099000916034355242) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 3490145) (lf 8707709960891962720276) (lf 11476787339)) (node (lf 1053944579064422562) (lf 1116985074618007576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832787605) (lf 9298167939321234718810) (lf 14832787605) (lf 14832787605)) (node (lf 16712114419) (lf 882808887433527356) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 909817291662245924) (lf 14161207443)) (node (lf 65424767508531) (lf 136349911810076) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555816989) (lf 945860934504169484) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 1004421478253002834) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 14362894422) (lf 882808885621522480) (lf 85837127537679366701088780)) (node (lf 96716463925156082222497824) (lf 102266795671606) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 891817740586237988) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 7969741112153366380552) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 8117540246923703418892) (lf 9463472261)) (node (lf 100617059377319) (lf 9297915697060171284496) (lf 129749620686904) (lf 100617059377319)) (node (lf 129755929673868) (lf 9298140900131284402234) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040911055) (lf 118760074313776) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 3260781) (lf 9002956945263654748180) (lf 10537246853)) (node (lf 1071961176664260774) (lf 1116988373152940056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269854691476) (lf 860277697908342792) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986896983) (lf 909834889686761540) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537312389) (lf 123158389325848) (lf 9002812839971183280166) (lf 10537312389)) (node (lf 35737953443865) (lf 8855364982673246896156) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980386013) (lf 1004392886789505044) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 122610042863704) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615890572) (lf 927848737299611694) (lf 972886377069330480) (lf 8117414157133615890572)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1099000915631702052) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 9002812823478508863496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9002758786880050085908) (lf 9597689991)) (node (lf 57727112241189) (lf 7600923328666862616592) (lf 8707836083671761879100) (lf 57727112241189)) (node (lf 794703) (lf 9150593972437638709312) (lf 794703) (lf 794703)) (node (lf 17181843694) (lf 1004410480989077554) (lf 17181843694) (lf 17181843694))) (node (node (lf 13892706443) (lf 3449251) (lf 7748398213060121411620) (lf 13892706443)) (node (lf 1466419) (lf 981897974504865816) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1004413776705437704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621122617) (lf 1062972120760156228) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 31338296188949) (lf 1008913529384468508) (lf 93465468076074) (lf 31338296188949)) (node (lf 7010609527555859234970) (lf 123156577386536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 1004411578487455764) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 134148204068959) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826967) (lf 1116999922454822970) (lf 1098999263142838320) (lf 1826967)) (node (lf 1035945575395639430) (lf 131956025983066) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 1004418176765280294) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 909801898499457032) (lf 3490065) (lf 3490065)))) (node (node (node (lf 756683911430455428) (lf 3408215) (lf 882786895388934164) (lf 756683911430455428)) (node (lf 57728185999369) (lf 9150666003643397701648) (lf 8117513259410799607882) (lf 57728185999369)) (node (lf 12470512451469747699730) (lf 9298167932724164952142) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 122608834625592) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 123158389325859) (lf 1062939679261130788) (lf 720655664502898824)) (node (lf 16443220147) (lf 1135039055815114776) (lf 16443220147) (lf 16443220147)) (node (lf 136904298930391) (lf 1004393985764278284) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754200477912) (lf 1062972120894373958) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12550643867) (lf 1116985077504344104) (lf 97860293378096) (lf 12550643867)) (node (lf 12953559197) (lf 8265105207707556298792) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1099000914557960212) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 6936642379230459625480) (lf 2105535) (lf 2105535))) (node (node (lf 15100813469) (lf 1008923977362178134) (lf 1062947375842918450) (lf 15100813469)) (node (lf 5973254153) (lf 8265006131814288850990) (lf 5973254153) (lf 5973254153)) (node (lf 15906726059) (lf 1004410480452206634) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 738667307924226060) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p34630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dd65ba833f066a2daa5bacb75067230829b9cacb153e0ccc56c5371a6d64db29b7c2f9004e0a5c0c38364a6db018c129536b8bb217543c942e3841e0b8a9b4c2d118014d9e38b8362926725dc499833f13c54d960208084a6c70cbc0aa808486cb0e541b25361872a1c5c1b2535f8c0e028c15142c387320b0a9aec39303fa0ea251aca35146e0b3c51e535b857e4d66320863d0b394d5e106808f05294d569aa927307ea49ba9aac40107d249ea1d7c7bb075d3dbe7b78fa501de40427b7c0f301ea3dba9a9c7810eee1bfa9a8c03707894c06106809505290f162d583c490ef16ac2fa83b3041a023c01b829526020f1242ec89710b91f9e44b87e6844316c4104887710e22314472880d119e08849a7c3450d2d4d361d9819925e21f3442f87e990921fa29a5c04f04514aae2ed92aa88b3155c06d8458a6931eec2b653478f7608141d6534581b2040a1c1c38326871ebc1d653418f360e8a99fc20107594af62d492bca67b4b04403533b820e1f8299cd30f0f521e4a99bc3bd0aba156c1f0533584064bfa2b7c7bb0add20b604a8292820f23944164101820e0734080456f8aae08142b7533381b603fa998c12509210c961c78324917b0e2c45e42f5804e4ab417a832ca65f0124114532d8ab64abc013817b03c9208e4798822a657073c0f080fea653226c3fac8ed0fe94c5627b8660a61f1c4c388859ca61b080497fc0d9020908a6108822884a3084c12852ab84264aaa97ac3930f6a0eba965c393075d48de0b9850ea44f157407292caa4471c642448514a3d3214444fc8a1113d22f60fc83a6837f011c08b8026837b06f40e481be903315f491386148f9b043c09a47c58b4e088218cd23306323f1c98690f904ee4c543e692230b3e47a42db92350be6087c40587c5117a206497a860e90330c647e3930d21f209dc98a859f23d216dc91a821f10161f143eb87cd24464c3c91b87352462206404892ff01554c5e1048807044147a618c8701a3d23f1a37ec7010ef21bf298ac031005e4c5c90b47cd86323f1c98792370b3e1f3490b85bf0b6e43e491a8277084e48c439a864d043e15cc983d31b10154bf6306857b0d314be643e88f30fd547a62009216a2cb1cd430a4319863248d42db930886330c6487c85bf26110c663058319261e08642e091e922c94bde2be92279172239445251e98be64be28b2c3192446027481280a322ca17d4305930f04321704104859f25fa4bdc40547c98c9e184218cd30f246e4c542c38585261a43e43e69217008a009c3e4930706311f26334866b244e04948f44319a61a43e418c908700724c3c91b82090b3e088440687c911a6202c3e288bd0f9a485c2db923526524c8639a8698903310d481247c181ce020218cd30d21f24c3c91b93150f9a485c2db92350b0e16140228027023247a408482090cd6167c995821d100e1f0441682e506920b8c18c88a51032046c91383b90b0215fc7418e85054645942fa834b0afa482c2e493212286409412a808f054e0a4a10ec20904394cae986930721f14bee10492faa65348c42139223264f1934985c5f30c211f3698690f9007a08242cf932510ba1f34407930aa64b0ecc1e253238bea1842986c5bf26194c8698c81ad022e03e4060531f87ce485a98ec8592637236445e5319835603ec06053178b7e43e298ac06526270fb490f53118e6e1a62980d30110314c3e2dd930d87f2485a985d30704414c269819216a60f09c48ca53058dae0564196530387f248ca111c20904454c064728856a5ef1f1445e92f6a5ff03b48ca52fd8b7e43e497dc03504454be62db92352466167c2bf808b076e193497c8611256e104a97cc0230032111c22483dd243d4bde30892f58c9e4652979c01900220202978c5af00760f12977c11102694bb62d88222a5d71b5c0ac84dea5d307b40e385630ff623cc44c52e7877219a40888480a5cb04d4971c80d0fcb23143f2486190c223943e952e1829a1aec96fc16b25bb1bc496dc7ef1142238296cc6370cb94b5e0e681cb05861e2419752d58c720b0a330c38f02961af419386f10c2f20e447988da8113026c06040878112003c04346138aae15ba2b9c6170ae6184a32dc65b0ef61982969c5f30c294b4618482fb20f54b1e0028003258d045e08b811503c94b3e2db912ca59b20b447288cea597190c22c52c987320b023b4c55d0c8611723b3c7670eee1da295dc00700024aea963c66b05c54b162ae8458a587239443052c191ca206295fc005000217d414952bd8e6e1852458c7c910ed1f0e3e188b090671f2441952bb8be6104a417c86511b221d240ac81511ce20ba95cc615256f218447288b8a56b16fc2dc9276857b0e6415e52b3902a239c40d481391ca204a40ec83111b22072958c1fb017206da957c15302ae009a956c15502a2009a1d6c39307594aae0378252a553156420c8458874b0e2c1d252a780f601f401352a58ca6194491f52a38396074c0dd52a18efa1dec1de83bf08b94a760e681d50375087e104821e937b1dfc3bb817f06c5245694e89e9122a0b444de529da53a270c166891ca53f4a7c328864d23554a7e8d6865324cd461e94f91870ca647fa94fc6510c9a461294ec2cf05b2244252cc2cf05b2296294dd29b253a00ac0178feca53b4a6c7bc80351ed14a6e016803300723daa94cc1f90745) (ReplayFast.packedGroup 6 0x4fce2ff829ea7e31edc99053ef8f364faa9f6c7b90cbd4fae1d2874327d3231442653e7a742106407180df0a264f962458026a7c71eb429f93a8a7c30af4161863d05454f7e1d193a7a74e05aa9eed2ad065d4f6e390851891df1b140a784d08d871c2c0b8838d0a461e640f6854f1132226c42187f5118a0d541a981a103461d0c3a08b75011e17d4335810f0c2222e49608107100a0a4c17186c30c5e22a23fcc7430ff223ba9ecc20327af036c08253d582f21c3c1aa53d380c609429e8c2a106cd4f3e21892c48fbf1f7c1d253cd829a05aa2a1c1ff0a8615b29e5c53f0ad94c860ff9320a793060428b53c783aa03fa287c1730a421c2428753c5a7464c1c30a53c3817a07ec9d953c1883a02929dfc419244d4ef606d93bb817a040a9dcc18b0e42145a9dbc355051e4b229dac7a507494ece06d81028fbf1f7c42853b181b24b229d7c7a707491ac631286b10ebd4eb699481a2a6e303649b853ab81b64e82465c85311954ea6101856ca74f1fbc42853718c724b229b7c64325914d8e458885aa6b71c24286534d8ac61d0c9a4c8c511354d061c983aea64315042b6480190ba2002410c82110054c660fe92caa62b017c03081e4a5db1f2c40052e9838e22b2970c63708b54b5e38488cca5a3439c2d790eea5331e6491bc5230ac54596053810096eb1d042d487429303085c9b742f5872e0bd2492c54f25d10b0610982c091f30e5c9b148f787324d6a47ac21326e123ce27892e08cc30cf433048f18b524c82476c5a922c923ae19e931491cf24944c048e592e62dd246fc557269123661c59340878b0ecc1e248d380764d32416c5f7105923362a892369193073c96b48a180724bb23e2c2090f89225e01f93188f9b00ec3e6488b860e4b42170c20f05c1086e104821a874f0e2c1d34291841a0a4214ac20d05290a4e1068292882f0edc20b4327871e0c9a11ec20b047908e610582388477082c11d4413876e104a191c38f06450d461c68350856b0e4415a42b387220aca172c20f05c921561c5929887470e2c1d143a187160e821cfc38b073d11fe1dc847e88f70ee423d447d877211f2287c5510a1d1fee42a87fa90a72154429484790aa211a41fc855107d1fc642a87f0838f22840e347f791421fda424c8a111151f7e45087de8fdf22843f7400d90920032408c84910211f7642487dc906f212441b47cb912e1f2a44ac897112921be44b886e8fb7225c3ed4879912e21e202ec8c900b9209646488249103237c44048c591da23aa444c8ed111122a647988a88f9f23cc3e7488791e6221a43ec8f310f9210e4798842907323cc41c48af918a234a449c8c511252106462884091232364448486591b22192415c8d910551f5e46c87d690d7239c435482991ce20a2402c8e510091efe47287be90e32394438477591f21dd2456c8f70ee922ae47a8774915323c43ba4677919a19da2bec8ab0af9229e454857c914b229c2be4805914a15f2401c8af0af92006456857c838f200c0e347ff9002071a3fdc805038d1f463ff81c68f9f1fec0e3405d8fa20172006c7cf00191f2e3e5800c8f8f1f1c00647bf8f7e00321a9c38d06a50d561c683548a1b154428644cf8aa6133a268c55309a110461db8410882b0edc20a440f876e103a240c3b90901158e2a78562a70f07e49c3538585024e125b4c39516d130861408c20875f08141d7536d84264db29bcc21526f14d9e1ca9366917b1e9c45e53018bee4c029d2c20126894cc63439330a5e30ecc97853a38b5a4bea911c55924454b3e2df92ce857f0e6415f42c587320b1222ec55d08b90a7610a829c85430854150429f842a0a7a288c5590a2110961df842488af157422b44558aba115222dc55d08b50cae1cb832a865f0e5c1974331872e0cc21b3c39506cd0d861ca836086bf0e541af42538426094a127c213049d0956109825485470854151449187821242126c21304990f7e1de83de89c7156c27144e18ab6138226fc55b09bd0ca61cb8328865b0e5c19642f9842e0be2152c21505490f861de83e087bb0ef41ee43d9877a0f621edc3bd07b5136e2ad84da89bb156c26e43ab87260eaa1d4c393075115ae2ab856aa74318dc95445198ab2146228ac5590a29144e2ac85128a2f156428b45698aae15a22b3c5570acd15b62ab856ca7230ef49c853758b724cba9afc21526bd166e2cd9374870707f41c152eb8ab64baa982c39726094e7e31c865ea73b0b8c99d8134a737041403382508fdb237c3f642c1849a094c2ea82c08ffb1ff40e348839142220a41dc8df10754e6634b885d11a94e5e0fe83aca72b1f9c46a53938bb21be29c8c06f0bb60f829c7c2170e2e1c4417c538d81c20374013538b802e161411453898b1a007c12853878a9e1e9c2b15071a0e246a40cb9018a5ab0e6406c92d4a70b0844021936d270715fc114538183d60dac9bfc17103411fe642a87f8a6f707e49bd4b698e2e0d82560c6350c66167254ac89d11bb237c46e497392e62b0454b833715292b061a1833d16d125ce1a2833b06822b02492d37f124a0d0c4b9537f868a0d04498534b8b7e4d2a9b9c7790f021d7a5bacb7526e54df69bb8b1e930326044f5833f12894dee2a787a70ac647a41d25379877e181c2ce5377978e0dac5dc53758b1a007c1294363872a0d8a610c04300c601fa410c8491041)) (q (ReplayFast.packedGroup 6 0x30da963cdcb2a024b1c18495111b9d4b1ea808de91b961dfc3c68def0df2168c3718dcb1b860e746e782fb1b8e19aca838697119e041c963951d866a2acaa80d51d2a1e545c6e08dcb072a1dfc1cb878d07262ec45d0833d178e1be418183092a02371aa8ec393154d545e1ca839929ed543e67e950f060e350401983091bde0bec6e38dcb2a2e54746f485a32a0d54766e583970726546e5e3951997420cf45535517aa1e0c24a8ac77f0f1a1be2a89c1611445543e67e8dcb072a073c0eb83970726373ca87830d1a8206d40cb8b0f16222c4c19b836d26fa1aa45905511873a370aa87cdef1b961dfc3c68de90df21b8c5598397072654365e3950b866a2eb2a84c39507324fcaa83c66b021e54141718835020e1f9c467813306861a5aa82c337066a54129a7c66b021e541c1718835020e1f9c467934f0265541e19c833b2a0b04cc9ca8696aa07373c6e58def0f0e1dfc1cb83931bda1d8439b8c2306722b6aa80c34b1b9d53fe2d087c8a9fb023c05754fb872a0e642f685f3054a028c6ec54f986964d5e2fa93568faf1f5c40554efa9de087aa7bc09b053953d640487c310164c6c2d3864f29e94b8e09992e30f8953d630885770bd553ce01c813325c6087aa78c675022611faa77c69729db22bc40654eb86963702a74c3970732539e031824ca95b13c4a5654e5871a1c2c45454e39072212aa70c21504260afa340c6850d01537e3858742a9bb0bc409394db8cfa0c52a6cc0390435535e3db93a8a9ab1de427054d384061edc30954d1839a4b12a67c7790f121962a66c4f70ac5532e05e81fb037553260c587210a29516e3cc945aa98f1ecc37d54c581aa035c01354bf8a7a1ecca5f53cb8f5a4f2aa61c1710e160d4aa60c20511bd52fe0ff856aa97b1b140a78326a977080497a548f86de2eda1d7c20101b20ebca4754b98a46068aa56c14d0d76133aa53c811100552468e183e9237151be13990ec8ff30dbc3fc459b8b3651bc87e826f233151be13e827721c5166e7d28fc904e23e221d7c20101b24e9404d859b057208541d7946f25960ea43bc83730546164c05d8845a55a009c174832c8b370b0c3bd83ad06e64f821d7c3af274a026c10a80d9040221141d687770ef60b0c2cd930d007e018c9b680270b120a8c0c182ed06c530f624b84e2908b0ebc9d2809b01b20dcc9f082a30b1252421d7c3af261906fe04d8215037d0ebe9d2809b04020ea41b982a30b260364965877b05860904115837f06d21ee43da877d0eee1e541c983af287a0a3c10a80a7292600fc953811f294e2114a568be6908b21142798c3d28fb11ac58e484597722c7c4228be0a7f311aca3e4b3f88d6117c59f4c3d83da52d4a5b85230ac6226442193f908d630f2a5bc46b194152d60f681730a3e4eb69d68562908b07b442254ada95e52b2a59cbab29630cf40a586bd064d324627784f9192152be5f384f9155d52b65578be51752178c3304ff7833606747fb54aba9522f8c28f8b20a95314742918b18a94f4d7c10a8519014206141518593004d326627984e71916147464c54a189ea528298fd233263e487aa52c15909c52a4628e8a90a94707cc0b554a189e6527e2738aee82471aec376411f8246047c0f2549d808a0212a4dc1410369526600880190109525e10094958f724b2aa49c381268552469b6930ca91f4b243bd92caa91b0e041d5548b82fe0de40da4c8182fe0d92537ca6f08c611bc6404a6f94fe118453754898302107c28b548780ea503a580cb010a3a2bcaa42c23f0589507e150863b283d520e2308c7ca90302f4080547f994a51f622f8c80a8f751ec6528a7f08ce3202a3dd47b08e211a463e547b94fa119453754798c86039422d53c182fa037c9e0544f829e513aa3bc09b28eb17fc150536186fa4d829d7c1f9275d51ce387817910860d52a38d47114fa118c63e547188da117c537484582e21c3c28f8355108a068aa37c0e104920b0aa36c03f018151ae24184dea8a7190ca29546980ea05aaa33c605054551963f7883ca8c70104040546182a20ca209dc17b027606daa2fc15909c1517616b8b62a8b7158c9a48740907f20fc3ba545984824f82a2bd38d05855136a2684830f021452a2ac3c1077e144aa29c0e5058551460bf81b8a89f1b14192544d8906144c26f8421255d512e913935f26dd512621081890a2d510e20c9442a88f053c36292e8a88b06140f254438eee1deca20c517287f0754962543da5961de43bd9430908b1fdc422543b8f7614e42b647f982e21c2c3fc81a2a873011c0605437871a210c3e78353028a0b7c196543583aa145aa19c7c3114950be11f82bf057a1e24a175431847e0b0ca17c1db065d50b62ed806f07bd4dbe072936ea85702aca14c7dd10bd509e0ff93f4a84b02f499953a7a74e0e9aa11d3490ac550860ea8104a83f181c962541d8bae0f7aa0dc8811139506621c856ca82f0e940d187f710a1150e3d68542a82b018c013414981724cb20a3c149028e0b8c41987c6a7ef05c49fb541382f605f4013541184560a2a9fbc36f27ed503e0a5816aa68708049a1536182fe4d82a06c7dd1185502e36787928d031a043c9540983fa1ee41d654078ef60b0aa02c037015d500e0328080a8031c7c1b253ff86e21e6c1d253fd86de1b0a9fdc78306c94fe60b893f78e160d529fac7b70ad9) (q (ReplayFast.packedGroup 6 0x4e0e1cb83992706093aa97c3e708023362a96c00f045154ae1ca8397073230de14f8c37053954a614094e8aa4f2d4c1668b58aa4b0e541cb952382320be2a8cd2db02d15446457869699e333c43718cceaa1f12c437f55038c9e38b2a7dc09b054953e604780aaa9d735041cb83990b86171c12a806319b1529e1ca839925c7181c05182a4a573220c4564def9b9611fa6f6c02f0f8937a6403821c9bcb17dc2094de184aa162c17c4ddd89ee321a55cc5a3157137662758c9c94fb16c410f4a7389e213dc5394a7794ee28a42758a7c944f155406981c6944b289419b8a269ba3043c9714ab98cd62ae26e5c879101d371e3c8877f0cbe078422d8d2d1a2e346c6838dc38892194c5364d818f0e075c24a84a70a2935061cb839919fb176c0378254995f00e40b092e2986f162400c8254819732bc6e88c371b02370c01a8cfd086e37b42d694eb1b964ae46578dd1186e36046e1803519fa10dc6f694eb1b8e10ac6ec80011bca032c6a084150a0e128c6ee4dc3995e37446f08ded086e10a467e8dd9012237a440787db015603cc6e14de9aa46370a6f0ccaf1ba230dc6c08de119fa10ac6ec8dcb0b5a088c98392d29b97371c6f280cb1a821cd46e54de1a9d630dc6c085ad1b8e37940658d412746202c98d861511da372e39d8dca9b9f00f42d9932510be20441114dcb9b9e0c2c6f74dc7986e36046578dd10866109c21a8ded1bb233f42d694eb006a4e8c0488dc1900e203c40592c30fb64c6c20980ab08d21842657c3f91bd1326604887ca932f193430847e389a618be03283de836302542fb84148197265c3f18de5193220344578c371b0200e440787e7026618bc0658caf1bdd032e06581b10d2e0d0c6e54caf986e360401c89970fc6379464c880f0fce04cc6578de102ca372a657c7e309523792317cc371b021f8c3178de4993330dc6c080390c5e088a633c75d187306cc1c347e3986e360410487e31bde22843f18def036230dc6c085b1132e00e4407880d0fce22bc61c47e3986e360401c87e31ba216cc633880f0445319e61b8d810b6600e4601c85d26491f8e28d81dd0f0e0e540eb878d07261abc35a84ad094237846ee851509be1f8c0c78c028fc7265c61b8d81007204d43f187e5112220346338dd90a0e32642934c67986e3604215842919fa4e8c6f64c39826a1a643928c3895731b8434b49ef907a1fbc0b447cb901e1f6c05741a5872e0e641c98bf3067a2ae2065c1a5132e30dc6c080390252032c2ba85b30b6216b46e88def1bda27bc09a87e110e212cc3e586b518cd1f2e0e781d70f95319e6f2877f039e0e4c59c84ad094215ac6ee8b370a3a12024f7cc371b0227bc0654c39831e0e541c98c0383360e1c6e749ef8b5a37b42d98dd1034a27bc2198de493df30dc6c085ad1bda16cc6e88199086e33f23e5c437036d18be2d98dd10b5a10cc6f640cf836a10d40dc40cb986e36040d280390446203c3178def1b821f9c61b8d810072265c09a813303d20824657839507120e5c1cc83930d5e1ad463389ef1872308c60194b102e2052c41e81c7019e032c3e54dc18c5e37bc61b8d81034a00e4111880f0fce265c1ca8393026604d46e08dc71b9e4b1e1b78bb09b8f0bfc6e58dc702ca19d46f084971bb937063178def186e36040d280390446203c42e87e7100e21c44cb8133026a37040ee878d07261abc254849d1bc2137c27c84ef18ad37060d28997186e360401c8de50a424c942408dd109423772317cc371b02069401c8223101a22bc40787e7132e0e5c1c981b10c5e2e820d8c66b0362371a4cbc111021e37741a68dc68c5f1a5c61b8d81007204cc19e8dca869b0e541cb831f824a1a1c17c41b1872a0e5c331866905f204946ee41a59a8253ec6f68c371b024b1c1858def0b6206c40d294f919f906c61858def072a0e4c3928735070e06c46f241a59a8253ec6f694eb258e0bf46e3830b1bde19ac61b8d810b62372c1b48caf0f0e0e543bf8389072e1e341cc8393014e06b4a8b83871b821c943af851b1722265c5d88ba116260d3c1a6831f034a1fcc3178693178e235c37d8811095e088c01e8dd08c5f16c410486df067622a410e862f294d53eea8892c705fa371c1858def0cd630dc6c085b10446203445786971b960e5c1c99518a58f30dc6c08395072e373c9638dc7060a04646e58def05f216c433194fb2a22088c40688af2a06543c34b5511986e360401a803d19fa10dc6e8550f8e72379437284ab1bc1540e1ca839702320be43318c371b020c146f785b10d3153ee9638dc7072a0e5c08c82f90cc630dc6c083051bde16c46e58dcf0f0e1dfc1c98ded0ec21cdc61194fb101a22bc349833d15b553ee61b8d811bde16c4a81821ca9f353ac61b93c51b0153ae2fa94fb1b814b1e6e18c371b0253ac6f685ad1b9e372c136821d100e4b049638dc329d637b46e78c371b020e541cc839319fa00d4a7c8b9117623704a8894fb05a2543aa75d4eb1b9d548e61b8d81043609b46e555218436547e3eb80aaa9d70e541c98bb12a1253aaa88cc371b0216b49d194fb101e202c3ed931b01620dbc30a550f986e36049d1880b263616b4308550198c60cf460f52c7872a0e4c5d8951729d530dea8795171b82372c1ca877f072e1e341c98de9258e35041868301060e37bc37c8dc71b9e1b8c1a58c172a3a) (ReplayFast.packedGroup 6 0x33142158437146a22ec46085a70196350477e8ee70c9a17cc30888c31022087c12b827729d23362662ca35117623042d380cb1a823314677821f19ba202c719931b29fe17d42f98e01294e3b9a677c8c11176032c12b827104ee340266ec3ed1181331666e8ce91182032c6a0879103c21dfc0e78399072610a422d81030cbe331468b8d1b1b8e341c329844918960b346024cc599d210a451a88bb1182169c0658cc529d2095c10f8807101e4b0c3ed954b1a5a53e404780cb1a8203cc7198cef1c6d34b646080cb1a8233c61f68e00998b1e443bf8ce90cbe07840e78103085228d445d88c10b4e032c6a083950732553c13b80ef043e203c3ed94f9015633140459536998b23040658d411c020fd46624ce99182032c6a08cf119d13406a748cc699e30fe44604cef8bee11242094a35946a32e606588c1117600f46a08cb919d30fb475c4cb98196230445d80351a8210dc1f68d16946b032c46088bb0b4e350465c94e904ae087451a83ed1c6532e645d802f1182032c6a08ce8946b22ec01a803d1182202c98d8cef146a32e46994cef917623042d38edb0f9217d42f98ebe946b10ac51a4ce987da336251accdd1182032c6a08a350be60fb47734cdd819623046a08cf0946b202c98d88070196230445d802f29d600e400385a70412201433586750f9235dc7b184a51e51230645d80cb146a53a412b8e4919ba3d642d688c1043a202c98d86510c21338e24b86fe99bb337445d803d006a3b5421b8d2c99bb032c51a94e904ae350477b88bb04363374696843707c63b5266ed54b1c2a023c45d80351c92203c3ed8cbf81e602aa51acce9019635041f78ef6918317d42f98e15294e3c4245dc0cb118222ec51a8db51a5a54a40158ce8946b32fc0658a352a5233742fa85f32a7d33760658a352a520e5c1cc806304aa162c46088bb19f200cc69e95251b1a00dc6cc8cbf1b1201c4a7585a1000e0014a7f88b9100a19acaa34a35918222ec0658d41146a00acaaa4cb9a9fe17d42f98d00946b22ec65c8cbf0c161e440f0877f039e03f432c9557198d22ee46080cb1a82337445d80312a7922ee66e8cbf117607840e7810519c6392245dd55319ba32fc30580cb1a821e440f0877f039e0fb466c8657020a38cc45d8a3499bb032c6a0952919b932fe46080cb1a8232fc6da8d9f19de0f9c6e14cef918232fc6dc80cb1a82367c6da879103c21dfc0e78cf9006e4e0c6cc4cbf819654a465f8cef265654bc018802b1a2154be669803719714cae06595291a821e443bf84292656197ca978ce92a9e32e2a97c0cb1a8200acaa84cef9a6600ac6774cbf8196350465f84371eb233c61f68efc997f032ca948cbf006254bc6744cbfaa6a032a460c0cb2a82230465f8dc319e25564a9ad5351da9556606595290f2207843bf81cf086e195c0828f5919de194caa6c0f514a1370e6cc84371b7133c671684371c9932fe0658d41197e33c4a94955b1c9133c66c48cbf918232fcaa080cb03c2073caa99529020a22ea66ed54d1b6922ee3c8877f0c161964065952919c6193c45d8a510bea17cc75f842b01ea3372671ced519e210ac78848bb819654a43c8877f0c16196412b8d410b42193c528861111761f0ca9a8ce301ea3362678c791019635040f0840b08ba1dfc30586591dee33a4328844901ea29b2460ccbf2a82032c3c881e10efe073c6e195532a5203f432c88c119d239247ac8d2d01da194452848c18f221dfc065865903c2073ca9480fd19e223042fa85f31a02555c6f994a71c6d555e327952a9a033404a538d1aaa5703cc5284cf18196350477e83f519dd23060659529118233c445b87db2a5653fcaac552b819654a46a08cd91c66552c68b80ed29f23802678c5a1019654a412b8d412a6a338c3e48e3299c716842e383f5198e338c32785ea9183032ca9482571a82230445d87db0f8654d4aaa955719e254ac6f94cf18b42193c67885c719c617aa678c0cb1a82336470080ed294e02ac0488ee699c70fd41f88cf1095a338aaabc8c10fb622e496080cb2a52350404782930156555caadce332ab30fd466355578726193c1668bc4aaa736d40658d412a9b0fb46cf4e0580c6518a6e1d541019655346e1952b1b09370e0658d410f2207843bf81cf2a5254246f980fd1bfa38546628e011a0203b4214845b0cbe370c702554daa82032c6a0954d2a52554c76a8ef719d234b421480ef011e3c44a7c84490bee1f4c9618412aaa7032ca9481e1039e03f46a087910efe554c214865f2aaa101caa7555599720fd468b5553aa6a032aaa8cd0701ea371aaa7c1e10f22116c66c8cc719ba194c079844914d95536aa080cb1a821e440f0877f039e36d46cf8d9919f24e0e214845b1b4611246c4865f0206194c0798a6c997f032c6a094e9270636d46cf83f5197d28d607a8a34a7074e0c0654a3587320e4c13e8a34aa83032c6a095412a5236d41f38d9eaa9754ac0655541aa82032aaa4c165022204caaa3c4b91b79551619a8a42aa870cd45c655419a820feca9e553f9b0a529c6d1553d87c63362797c111072a0e5c1a682f90cfe3cbaa9dc10f022236341a68da8aa73140c33486d90d2d3afe6fe94a71d7d54de2ff82a4904317dc4109300aa6b350475c952907ea334aa99c33d2a630d0c5d05383872e0e64126800f270554bea948d412a5d)))) (q (q (ReplayFast.packedGroup 6 0x4bba68bc7150a21344604880aa9a1b02442f9841299f3345c0cb88d50fce4bba67ad5110af933c63f4813299d31b5ca5248d182260b94468822299974d8c992423984721fcc2d98ce898cf0aa471f4815872a0e4c63342398fe606940658e5d1a223564a8b8039021e37f46788815199608e2468c107100d205668d80ca84732344403821f0aea15c4171881504712346409810711a133c60d28e5d01960c6c73b4cdd8f9e212a65cc1eb282d31060898675090130fe51388ac9873002c1724c1790a6238a598cc3f1882147c5984bf7915e22fa401c2e5106e200a156c0cb07120aac15692e896530dc45dd47f3834a36643f98d908127082c0498057001925ce2fa86148fe73634065831b19f21fcc2ba85ab0b5e36e46de8cb91b0a25cc5948bf71a7a12946d481131871304e283848097ef043c01d813326760b8a594c0cb06360e5c1c9953092e732e46c28395072625cc1a58d970eb20e1c185818f1a7a043c01d939c92e70e541cb86af182d1fce6c687f31a7a25cc065831b182636f45948bf71b512ca633580cb06360e5c1c9811305c620d40838879119e120434c86970dca0d0c6d6814109562ca42908db09827032c18d84a5096236a46d6867502260b8c41a887909de11fa5fbcdbd0efe073c1cb878d093e12646d8856d1b5a1bec3728561185d25ce065831b072e2a8a3f9ccf91b1a00ec08780cb0636362413087f3031e04d4a8b87e11b0a204c08382a911a308e42bc82e28fe704a41ca8393061e0c5435a8386834b25cc5fb8cf9034a36f417f8d911b2e545c6c28cef1b1106964b98bf719f20694a8b8d84834b25cc5fb8d99182633e40d295251a7a00ec1ca839705f204241a68da90cd234dc34b8c3925e236e442f8d170fd204d409981e90fe636420d2c34d1b5219a42c88cdd1b0a23446dc81a5187310e42188db11b4602542fb8507090220bc20a41a58b2233746c2834d1b5219a4001953b1a7a0bf46c88d97264a216c4578697034a3622468c59119ba36142fa834d1b5219a461c8d3d05fa365c39b869911a24c6c95e4c39869a36a43348d4111aa1a64392839507261cdc39a8d97187236c25fbcbf70602304c1a682fb1a6633c473b8d4f1d0236d47394cf19a660bec5fb83030602304c1a68cf51a223a74a8b8cf11bf933d66868cf51aaa545c6a28cef1a9134363bf860b0f0e1d8468f8de11b6a34326f0c3932a2e37846fd8df30e6e0e745e44de1822219a401d80cb07320e4c6da8e290552370ca828b909b870e5c1cc8b8c9b6b345c69bcd4111a9347e68f8ea32a2e38ec6778e089a670bec1818d371d6a3a64a8b8d331c392fde181897317ee370a699ccef1ca12fde6da8bf71a663a4c17d8eb12a2e38646778e4c97ef304c5fb4dc78df21b8c9be4bf7aa121a2c1a683950efe1e341c9830105f62fdc6a28e091bf237ec01d8dc725de1be470a86e326ed371e3f28c0190b64bc25fbc68b01960e541cc839317ee39cc71282a917222e3c261836d06d62e742a48b0c97ef371c71480cb05521a2c3bf83970f1a0e641c986f91d5e1b8c600951d17ed371e34583950efe1e341c98cef1a9238ec01d866902221be472486e326ee1a5c9ca81349b6b3b6ca848dfd05f63a746788e7699df032c1cc839319dd304e4b980cb07320e4c60985af0b52366476d82fb2a1238b474e8e7719de37f2609c973182616ac6da8dc381960e641c98dbd1ec60beca848eb51d3239446778e1c9b6b16941818db4982736641818ee092e7032c4b985b30b623b8417f83051cee3a746ac825b0072304ca6c880f0fce04cc09a816503363b242548ece99d328d467480ca9b3f4c94696d31d0c213366040828292e734b44b980cb007a3362609c1091e5d1fce345834d05be0e541cb8393067a0d0c60981710986146c0d187f310860d4ca6186670d3135de0f081cf020534b64b98d2d1469350642e92f0946b00f451a4d2d81960964712497392e63b5268dc2591c59345e334931099e3032c1cc83931c5a33be154839d172133a612c825b1c492ade19b8343156d0696065839d0552069266ec395073253ea66cc25b146b28d410f4c038dc61a5a4b9cc0312e5334e3318696980700f4065825f0f8a28d6601880e92e7032c12f821d1a22201c4058809102620ac3e1897319a6336476d95030196172412f821904561e443bf83930bd628d477082ff1d3a39dc32c8e2d050a0e745b94cd9807e32e46fe8cd91c5a032c2e4825f055208ec16d80510f8133663298e2c92e7201c4098d110196172412f8055047625cc76d8cb91bfa332e1548e2c99730e541cc85ff29f525ce065825f0b9201c440487c312e6540c2f549738432032c115839707260a244b98e76946b1b8c73b48c18bea23b245dc0910a0e1052065ccef118233a451a83ed117623042d380cb1a823bf410e880f10121f6c3e18cb9199653ac7198e7d0ca617ac1fc84030dc63ae477784ad1e01332e0658d4107f63ae421b8d1701de53e251ac8c1080e33746658a35019635041ca83970732398466c8cf11c01332e51a80cb072a0e5c1cc85890b22095400d806305f2332a680c02105f133c6152806300423782674c8c1019635046778d01294e33a42fa8cf099d3230432688bb0b4e33a2680c8bb1182169c0658d4119ba3b9c32685f319d30874662d3070c2128d646083ed19d2) (ReplayFast.packedGroup 6 0x16942bc85c90b8e36c401b8ddc9b63156c2ae8df127223c0a669ccd3081b0ff47a540d18aae156c2ae840d18fa31bc27580d09b47156c2ac8da299a700dc2d2932510b622bc66984ba9a7f147434d4cd38b4a156c2ac811b19a6124264fcd3f193d365e2ab8d758ab6140a69fc0ff095e3ce420483f119cf339c5758ef49a63156c2ae85c90b8e379c9c88ef499db17fc3134c9f814e10f2227c0a701fe07440ec844f1ae2358c0db8091193e21c46768d3f0b4e00d4649880f0fb621740579325033a35746ab84a105fe359c5a18d4c99db327c43886af06120c0c6ab8d4d1aa206745a18d67092e35b43738b1e993f1abc04885590fa6201c6498d3f0612355c6a8819d015e00dc6ae84a1095a359c6b685070dce2d22649c5a725f52d0e2838c40950b1f246a5444f894a12e407f844f061a36746d98dab1b4a169401b93250a0e215c4388c41060a363a227c4b1094a12e407f85a7006a365c227932510be204410f827114e70ff4721444f8aae156c2ac8ecd1d8e3b0c2838bdd09ce2f5207fc0ff089e3cfc518c5570ab61abc28144cd833604d2227c44f099a3b62227c0ff089e1e3c3be84b3094212b425c8f4f1e4e3cfc6ba816319da2bac77d84c9146210ac21b8f130cae141c6e04a3181fe128479384ad1e7e113c25c8d7502c633b45758efb099212cc7a785570ab607440ec8d31036e066427a8b42945f33741d148ed8cd22a1497740ff9ec21e3c3c2877d0aae156473e8ed901fe23b479f84351e9e1254793842b086e3c4c7ae875f0cae141c39a94b7193d23b607f8e7d1db23d843c2877d0aae156c4768437086a28c2476c4ef089d03fe73e8ed91ec2113c07f88ed1e7e13bc7b08e7d1db203fc4768f3f0f161df437b8dd9145e3c4c3c285570ab6109c2148a319e9e3d743af85610e6a324a517caeb1df6113c5178f4f09363c9c26484490ab615746d88c6e945f113c2838f27094635d40b28e9091db2bac77d8d310ab607440ec85590aba129c24a84af1e9e3c9c6ba81b7033223b4789850716760f345a048ed892a3c9c2538f4f093a10a470b8f5d0bea23b207fce7d1db228bc3be878b1e7e1bdc6768d31089e078c2ab855b03a203fc0778a72945f33b47408f4f1a62078c2ab81d103b215742578d75036e066407f80ef145e117c51847c791621f1a740c44f094e12d479f81631ae939f62668f3f1cd71df42ab855b0f163782730c1f3152b1e7c2b18a950de137769cc93249bb3113c3be85570ab61e2c2ac8f3f0dee37746ec8c8a9bbb155c2ad855909e2377270cc5570ab6382634b8e018db2140a1e2c5f310ea22c4432885b082a00041e24deb80ca4cda678c0550f7d2bd62f98507081d2bae2ad855d1b31133657a84cc9273043c09944cd87ca3bea265c3070ec912762ac855d0146181c212444f9272127479f84ab094e124c2548d751db23c9c7b08111007633c4978444d899a132c227844d25d12b1600c80c0893b139449c8aeb0ab6157424e83bb096a12cc24d84350866109c6ba8f61158a3c9c6988f5d1e2638041dc8479099200cc04885f30b523bec9c883d907b637ac2e1805104164bb224ecaeb09ce1272700c55b0ab211dc3358f27266239aa24ec49d0f1613943be86f715d6155c2768af8893b3b6449c8aeb093a3c9c2648efb15eb156c2ae83ff07b6019467640d18aae157457a40cd819a03443df4af595c213a45724ac58aae15645788aeb0efa1e2c79f86f715891cfe9f4873e95b7156c2ac8d1895a7156c2ac855d07b20f6c2c4801908492b162748af2951b04cc542d3950d3124e67a787850efa1e2c2ac8e9115b61be457a875f0ec60e141c08e0912722bcc28f8a8e92733d3c748877d0f162b6c37c8af50f0a1d7c3b18385070238240ef8559150a24ec49c8ad3066e0d045628e0115312a162ae851f150a188c2328a8c9c131e140ef877d0aae1e2c49f893d15f22b5419b8341158e2a6c700c6b10c3a2c06196832f05d62bee123859c95eb3d3c2ab877d0f162b6c37c8f611d22156c57d8b0115ea2be2580c51d15692bee2ab85590efa1e2c56d86f91ec23a442ad8af315eb1b947004adb9e9e155c2ac8adb0d6a2a265448afb15e2148c57a4afb8a3e148457d4adb9d223d3c0e881d915b605040dc4adb83be1e2c2ac838505fe0dfc1968adb158a2b4c19b86af15e52b6e2ab855915b62b5456383370d5e2be256dc51d15b62b3419b86af160138062818f3e9bc31be42814cf199e2217a6e0c5570ab615642ae8c87191211946344dbd8f1e1df432f4aeb8f1e1df432f855d0ab62b742ab8aeb08ca2bb26dcd3e90e8136d627684f309f22baa6d8c6d90aae156c27b8c909b53018c0424da3823612426cfc8af116934661e0933099ff34649c88cfe9b3301941ed4cbb8ab615741f38d1908020f6c0328cba9b2f3ce47a783fd1da51d163cc87449b231aec0a687a106860e9c42787ed110223740b58d8d89a20fd43784d858f361c249f54d598be616ac6cf46738ce61c2c1724d55842608441424a9186f64d9a544ca8915222a2a6a7c7b10dfd35160e493c694ef1ecc9d44a7394e629da6a0c349054534f62bd84808ce319c433a83529a6f4e8c04885f31b8134ce09a87e50fb1017602e87fe91e302a420884670a4d23b647688bf115e19a44784d1f988220d643c8834932f4bdc4cb4d1b832e)) (q (ReplayFast.packedGroup 6 0x12b46b38d5d07724d4442c931b150920062fa820d1c0e1cd46ae84951ace0ee470d47f1884e33d2348c6150fe203fa30ac47701a2001424e80ff1002361c4cb8db30c2a36742518dab143636bc34884b91b7d1a462d086e10cd223045fb8690943703fc24e8d87132e36cc30a84af1b3918562fa808f0b420ecc01b8e071b7e0ff46d784991b564d4442b885f10b221c43ee931b060a02bc30a8d8f0a4231024cbc4271b3a12ac1fe8dae900303fc23b85a1000a127450d8801093e29cc4cb80ff08ee001450d880107fa2872539ca1d07fa29ca50ec49f143a32fc2558f1e997f19a418684ab1e9529ce24f8cbf1d8d287624f85a1093a28744cbcdff19a63b1c10685f50772265a50ec49d143a0ecc2d0820d0bea12ac9a88857100a17242e38dd8943b12ac7074801943603fc2d0849d1baa20047098dff076629cc70784991c164d4442d88af143a19a43484a1d893a2872539c3fd1bfd28761868e1e8d231cd43484801943603fc69688010cc6368c6fa830d14e63d2a400cd2d1baa286c07f85a10f0a1df43c5830d0ebe1bdc50e8dc1100128762fa820d0b42334c7698ee50e6a287440c4d2d841a286c07f85a1093a12646fa8d2d1c463b1c1dc8ddb117236947184e2381fe286c24c8df51a5a1684400830d1e6619d41808e709a5b34b407f4801876617d410688009beb17d410685a11bea0ecc7038d311e4619a4400c80126a137d62fa820d0b423b1c6698e231da5375650d8dd51be9388e1dc87351c3719a440c4df5893a03fc6fa86e11c1e3b3479c8e078766230498e93509beb37d41868f4a9beb03fc1868a7387fa3b9250dc4b9095e029c07f8cdf0f1612e43be84af0dee1e3c32c81e30aae07442ae810328f511de07f847700091f26334869681a3001407f87c901a211de6bd8ad31dfe0fc41f38f45095e3b7a068c0d11a96286c00287c901a203fc3c7877d0cb211dc71e84a3093229cc71844778412169c23b8ad31c6911de2fa85c70772156c2ac864d132e2f6423b8bde9bb717d44028cbf8cea19a472f83051dc93286650851f194d286e002849d01a237d23e4c0ff07f200142148e3101a300d407f80050ab215746ac880f0fb603442fe8425011632fa068c0ff1ab2202c98d85a7000a12740688d47143635ea068c49d0f1e1df432c80ff1ab2202c98d880f0fb600d42d380d10f92386c07994f88f93155c2ac864f0f9215cc5f28bdf0bea14747094da59dbe37fc50dc5f50f91034607f8d59101e217413880350b4e12d425b84ab264a3b9476f8ecd0dc253d2002c0d1089e00146d28e0701fe08242d380351ab2203c42e84b50956286c7618ddb1dbd381e068844f000a369401a80ff0b4e082471c8e4f2746376e2f9849f096a12dc73e4da581fe12ac21980350b4e001c50d885f102229cc6acc0350b4e09c410f4a1b87fa376a003c4031d990016068844f0efa074450d8037000a10cc6ce8e31060e0eb425b8ea31dc9001607f802b006e127c6d2800519c22bac1f68eec800b12d42d08037000e00147618e3119a617cc3e488b9100a19a425b8ee49437034422780ff143635642558f4507fa369625a8ede9b170c1c7594d5981a2113c2198d590efa07446c58d9d1c620c1c1d68ea29b17127c07f85a31b161e140ec8da5060e0c041b18e230116385c7034e2b82260b926d2c0ff0b4636940488e239d024c92703c091011e381a6c5ce391c7a362c048932510ae217c42d81070fba22bc05783071c5619a41808e230d32044c1b782e49d470c1c750868b01fe1df43c586f91cf60e74749c6e3178d3566068844f14363a4c6ac4e9d860e3ada749ce91086636741868ee49d230fe407f4e8181e650aa6accdbb061a3d9a50dc44f01a203fc50d84b5096e3c6472a8ee50c9e3562696c5c90b8e0c346d84a1b81fe034422784b50956286c2f98ec307fa3c3250dc0d1089e12d407f85a1093e286c7838e391d860ee43278d2d26a1286e3c5868b0efa034422784ab0dee12d43c7860b0cb203fc24f83b7143619346ac4a1b8b423b1c6698ecd1c6219a437087c90c9e22e450d88049cfb0edc403880f10ba4c947638ee519a619a44024e6b8d7a22a270bc5ff054538062e485c71b07360c9c88da09bc707e43d383a723d24e1a6edd3251d990346068844e99eb357467a8d5f15d6100465e4cf587ce357264fc55b0aba17242e38d432722357a227c44f01fd1fc620483f1197a2bac6af444f87da357c5758407197903462278c9f01a21fc46ed84af094603fc3be878b0dee378c2518cf50a0e10241f88ce115d63bb26f1c5570ab2157478f8507193a117c63b4ddb993e113c06887f1094603fc2578de31bb537c61f68ef09bb7155c2ad85591e963ccc28384f309da321a66fcde31e961b9c74d47f181fe1fc42578f0c8fe310241f88cdf15d63ba23bac55b0aba17242e38ddb27223ba223cc7f10ee90f3e23c83cf0f7d03462278e6b01a137562ab855b1c01334e2ad855d0b92171c3e3cdd527223af2206c3b71686044c3e340d1993e113c07f877d0f161bdc2068ec31dca3b343708cd31baa03447668cf58aae156c2ac8c8b193a13ac57940d18b92082c37085a3076e141c7638da301a2198c67a4cd39d9a156c2ae939107e23af2206c44f01fe10346698de38dc61b847424dd98ab615746f193911de1103620680fe9b83) (q (ReplayFast.packedGroup 6 0x2874621816380ba2cc40dd81290ab6157425684b31bb2058c65693911dea155c0e881d90ab2327a656c05d16621f1c50e81bb188612b46ec816302520744259855703b215646f38c9f86121ad40dc8a88988701745988401099528762ad855d1b051f1e3e38c43143a36c4334805d166200bc13b85a70aae156c2048dd9043e20344578e08943b01745988a1d089e12c42048dd8969f156c2ae8e352722371250ec05d166209dc0688caf15091f1e02e8b31005e09dc2ad855907824cc464f87c71b62129424b844f1ba2058c6ec47c78ab615641e09331193e017459882771bda20344578ab91bb219ac2d38e188997156c2ae87c681a3044408780d118861a1c64f405d95d601741fc84031d7a12b46ec40d18ab6156408481110922310a02ec05d0b1a36c424e8aeb01a112762ad85590cd219ac6219331193d03460688da10412375c0318db10b4601742c7858d0b1616242b8849d169e00142278a1d0082368c2658c431dd20ee440285f71c06026c0138109023232ec64f4b4f81a236846d885a300722a14371827529dd127646785a3032b300c54240d19bae031603180c480bb37ac6eb806300ba3684062c2810086021202ec05d193e2a1413a85a704122b6c62183b91bd615c40ca8e0307f23af40688a1d08563ba42fb80c5089e0c146d88669100a37a2068cdeb07f23af402e8c9f150a09d42d38adb1886034401a821f101e20343f388af2a9237642568db1063b1b8c3e4419580ba327c6f58dd700c6084c0ca8005089e287402081190136009c1dd83f91d7906566f5849d1dd22a1413a85a70072087c407885d018a4c9475e40c580ba327c56d8c43150a00e413a85a7043e203c3f395491bb237ac06284ad0cd236c2062c3bb04ea169c01c821f101a22bc403820915b6310c1dc8dd7042615c440285ed0be63bfc2db859d0cfe300c6d8405d9bd6375c0318071169e15c43c781e303be15343c5820f05be2a14196825304aa095c1408da12592169c24e8ee9076e32b46d88cb3021e00e410f8807101e041c3f387db197e310c33a82e305ca32ec18e8a1d01221efc05780ab02e20654062805c9977127477483b7013632ea65fc497026605946ec4cbb820e083c40282e50bda3502659cdd7050236842d3825705be083c2b88005089e28742528c430cea0c2c04d849d1dd20edc3c281d906c6087440388050bda0a8a656ce35150a1e3c3be85570f16157434586e30df2197c329947e99432e1422f8b7a993f156c2ae8ca091db066c39c88ec969f156c2ae8cb3272232b250dd4ed043d1dd601c81328ae317242e38cbb18862a1464f81bb143609d42278005143a31046ec85710af20ff4669842b0eea12e46d88b4f119e235c4388811043e000c2408507086a34c265dcc9f089e17242e38c411bb2128c1fe8cd29943398c9c88dc8993f31042e385c91bb22a140b2878b0efa1bfc373855715f2156ca4f4c438ab615746ef93911dd931063be85570ab61e2c5188de0969f15c42bc8c029663156c2ae8cdb2722330a542c55b0aba39fc9c88dcc94e709dc6f64a1d8ab6157467f4a1b8ab61574700499781360a82460c0632939132e2ac855d013a10920ddc7f101fe132c0dd843519e9200634b8d9f0bd51fc626581bb087203fc0dd84cb07f21e3c3be8657086a03fc2ab878b0aba3b7c73d864d061a1be477286e328fd132e0dd800519ee03fc25a8cbb1a2906ee3c2877d03761fc426587f10376200418688c11ece3d5c39d8e9c9183230439a87391b1523067a98737060e3ab2400c7f103761e3c3be865901fe155c3c58559061a1be446088011caa389c3718ca91946147c0a08b5090032fb43278f6710023a5a460cf531c8e3d5c745864f0dc632aa3f8cd71037635ec3f88d7f0e6a1e143be875f1af603fc3c7877d1a9619643278bec914b32845a747f181fe06ec6bd85a11ae2327c3c2877d0aae07440ec855906060c246a683630372355c3b28d51075a083c39d87f11662359c1a583b90cea351c24e8d630be62062400c6e317dd11dea1985ea837700140dd8cf708624dd46b1825708ee351c40088c1012a2292460cd7f01fe1e143be81d103b21e2c17d81b91aae0d946a883ad1b8d229607f8d7f0b46351c2fb820d076e327c0ef877d0aae156c3c5855d1a9a19ac45388a510ca1f0c20984491abe4e446a183311aa21be4371831b0bd611ac6174801800a33dc2188d6308ee351c2fb820d076e03fc64f87850efa07440ec8303061235341b381b91aae35441d6834b0fe2359c21b86910b4a35723f8c4970d5e35b4373937c8d23044c33a880288ef16e43c281d90bfe026c151847706c60c0c34844778bfe026c151878f0efa0dec23b4691813651d42ff87850efa1d8c9cf8626837716e43c787850efa0c1c0dd85ff061a1d8c23bc65f0c4d06ee74884770d220c1c0ec878506ca03fc3be878b061a0c0437c8763086e34146878d3b1a1206ec6854691886e34aa23bc30703b21e141b280ff0efa1e2c6ff8ed31d420c341808ee50df21d8c72f8e7b03771ce41a586e31885001607f800501a211dc2148cf5085210b407f83f9014e07440ec8d9d1da60c1c75081bb033a1a440798e308d23029c0f181d1020628b230ac19d015d11de00280ff0c2a1fc430a86911ada001424e8d4708ee03fc6b885f5193e16844008d7f092e) (ReplayFast.packedGroup 6 0x2fac5f281e70f2e1b0c29194cd1561179678c85e51d621a445e285bd0b7e0da43bd8789044e0c1c17d8b610df22fac3d08ee924823a3c90d908b23d639ac1d181f1156139ae01d810f0cd61e841c5859f0f061dec314884b264a1ac442b8bed020e1c9c73582e29e470cf41a28b549e3319447584f1395260b545534f1186860d145ac4f0797420b545aa4f0181360af277fc3cd09a13bf655382d914453beea2e8a529def3bdc16782d516a53bde5ac82cb17213bd60b5814502960cbc5d54eef845608fca594eed865a4c140a28bd909e205aa773c53f0ebd3ac62de86910ef61e242f286f9247e3b9c5f58eb11dd30d145584ee78b7a1e243bd86f9252e4ad42cf8227247e1dec7738ed3060e0bec86491ff00764d3ca838b589dcf1dec3c48ea32596072c91f830705f643248ff832d00764d3c5aa8b63067a2a4a2f2c5e5044e1dec2de87890df22fac770c5e916c102c60588edb83b603f276cd30d020a3b5606d86449d9f4e1c8f488548bcb16f43bd87890df2179476982271d9d3b4e10092ca9d9f178c764cbc705aa2d8a2f2c5bd044e179275fcbc71d730b6452945e58f121dec37c85e49d6f294c1688b9a9d6700840604e978a8a1d7a713ce2705a20b3c5234e2797220b6452045e59c4e0b5c2f28a528d231dec3488e9707563acc3288bc5220a0e7487e4eb5847e0cba759c77b07561e0c3c485bd0ec21be43288bc517da2fac759839d0e6e4902759d20f06823ac61138b60816316042bf87911a8a03f46a180d90c8902b635e86f0800302c400080ac9d5b119c5e74ea39d46291c16a8a329d470b5c16c8b589d3b05fc1b14e978d22499c70c912d044e1dec1d5923f073a1e243bd86f9178e2d6473ec345154d38662de912c918f23744634e0b879a44625c4c0d905791a463488e1896e72dcc5c4834315391ace1fc92048d23193c3bd83ab178a39f42de8e9721e63a74146828500c615fc3c1877b0d66382c5f6869104aa0dc415c8c8116393a762de877b07562f1474b90f30f061e3c5b082650b36434447a8e0b8b021dec359869105ce382a74bc6ad17d63a4e1a18ab09d170b345cc4e7d8c9e1dec1d58bc50f061e243b086f917da2fac73e839d0d221cdc1b89101163a089c6408b611c1e09948a44e7d8c9e17a45b0822722121b8c8794e198ef60eac70c910721fe0e743298bc49ce343fc3bd8789225e1be47494e19844e3862732c2b90c8938663c4877b0b7a1be43c18761075639947388e191cfa3a067138b609cfb099413d91469c3316f43c4877b0df239943c187610b0a383c1b281870306386413d827d1f96010ca0a4e718d2239c42f282d5178d39c65ac8b6506da2d5a732d26b24221b8c13d8b629cc703640fd81049c332d947318b57039205fc1d68e189cc70db41b78b59272e2c0a727c06507b920fe385883e9c8f19ac08782e49c73190c6b14e358e6a2fb2707c5810afe383a713c5e316c5388e09a800b015d387e0fd80fc9c37043c6564e1996ca2c0c1b88b589c270b4c5e2469197da2edc348836d272e2f12707c2b904a200641504e0b8f060d841b182b91c1302841504e07945a29141b78a548d232c74a478bec87730ee4348440d841e1032468c67511a120861db882085eb165c17a4c038b46300a701c03b264936462768d9099f316a467c4dd180723742700c1ed297137fe0f7948691eb53a447a493783da24da0d1c51f034537d601a821e9bdb00e410f4d1b8066346a6f5c037264937a62d592d29bcf16849934a278722289a358c5450d6123ae3cf88ea9aaf05546ab4d3d8dae34f26efc36f298514de29b94889bb707ac9ff4dd987664d4246fc20111bd20b6106882c9143082445048558f4e21523f8c1290fe1375e28094be9bab036c9704dcd839207540814dc987da0fe48854dc7932a0b1c4b44dc58c9e2d826e0c59b04da09ec7c94db3811e17d41494db1a7c20a726d2c41d01be115a6d1c6d728bd362e2998d8a864b1af41924d9f8136025c9644d8b8906360a6c3c65b086e04026c1c1810a2935fe0ff85689af701140404d718f121e0c3448ac09acf01b41ed4c7ba6aa3f641f18fd494f7074c0e581b694db29b453d846308de31ea53dca6d14d6118453d4a6d88da11ac22f8a6c9ac7174c1ee4d57848a0cba6a8c27904fe51ba6a5c4631891351e6a58d511a8e0fb47eb4d519aa2352e1fd8d4a9aa3351c7e94d4d8b9208ea6a5c40707de49c26a3c3f907c63f6a6a1c55d01b607926a0c1f102d134f6a528159092e138249bc51f0ac524d649a89370b3932be2748cae9a77224443a4d3188764b142dd8d2d8c761672695c52b0832342ea21856d0392073428b87832589341610287bb0ad533fe04d82a299ef1dec3c1875e99eb1564a224cdb8406040a669c1fb2849330e35786fc997f05b40ea93b6834705cc0d14cbb83da06820d1c1ed0345033606480cd0fa602aa659c337066a2be2657c79f024532b633582e2982704446094c9f8222043c7324c438ab61564542c67d092128760318080917700e4972821e8f8f09c471344cb90fa236a24ec79f296906562838d3d1175058e1f6805c81a30cb41d688e480bb01742d18db10b4a132c3e381631439017602e8b310f8e28740dd80d102c22a12068cc430776327c6d8849d0f8e28740dd80d100ba2cc401681330fce23540ca4c9f8f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x50ae5f68b1d284b148c1b88ece8a9315243b153998a72159a976d2ed273200042c0857f0ef6505ea0b864501b2506666d84392751505e101877b01b650640815415847e0a12996c4f9029a4cb29ffc2e715214fae3219146a7d3074c19853df82960c929a8c46117794cb61e691198d761342810c84b10a93bde29685168cc3178c27c86609deb389c5288e8b9d162f12777d1191dee2f141638b989dab16e41464ea3954e2a841678ab09c1700f49924d3d822e056a624c461189134c605d92ac8bc3118460d43198d7a0cf437840b183f602f476a40018b0e3a8c96e93511c162ac405882190ef63b4c5e281f1035a2fac1a1800104063b541428ab109f20c6403885e1047e3bbc5d5883d02964cb22f0c0f900fa01ec2c385850b0215fc3c8878f0f124f7c322400195622fac1a184f9063201f403d807101ce095c10c85870b0a167c3c887830ef61e245f2850308be2f3c06d86b1078e2fb469885e106e2373c58e8001204207ec77a4d31878e190c2c385850b0615fc12a85c11a7a12a42288d30a7bf095475892a7255a0cb49e3c12103c93ac606d8eb0a76f11842358bcca6ef1af40a592de9c1706b495285871d4602c410c82850ef64b74769935100fa01ec2c285810afe1e443c48e0b154e2f1c9bb833d04062e8411f88450c8a035476a86131d63026404e8d430db6115a705ce0b1d622acc11f8e0ea73b1cec39b923ca7334ddc167939588d62e5c321938388c22f329bbc46b17854d8e27a87a71e7d4d5615382db1052202410e53518b0e3a8c058821905194d3e2418502a6772f0c99bc2cf172d4cc65c883431541382e1a18e0aa63b05ac96d86eca5bb4c7495a8a510c862e6416692dd17894cb63f7816aa6570564197532789fe1bfa98ed2b5259f4b3c528531188d6293a95ad2b525d94bee03182848cc31e74330517d807a087a50ec285008a28728b7c01b010145b68be916d07ce45ba976ce270c8649aa972cbbd05b22922970d2b514a24b769a0846d17c94b4e32192cf88c62f3a95ad34108d611bc52752b3a68229b294bc1cb0c2549ae2378461149147fe27c8660a3d72e8416c8a42a3d307ac8a4c37111b1451e8838be4a25f222442651199dee2d82885c64308c22d6a880c0350fae53e2000c03500021f5e3eb821ea1931dec7694ea38ef643247698ea2a1933a8c86c90c922022f945e282c717324426321910788be2f3a880c2d517860b5477b864308ca2ef2864cea316c21dec76990c921b31dec86ac5392751432677b864320b32d6c2328b5e91571c244554ea39d462d4c3218e1314a22f3c9a0846717c93a8e7518b530c86384c16b8a49268211945274ea396a6190c7518b609fb713ec6824ea3946611a45ad4b5396a62d8452882c91731384e7518b611c2629427e9c3dd01c20af271ccee900de38e264ac4eb19293b562c0857f268a3b527e5c5030926138a7cac183254d3d9e1ab83149ec709ec13090d69ec31e8479f4f5d85f60cb27acc22705193d5e1a28ad69ea73d4c7e482651f313d4e13e826322893d3e2f48fc89e8b16042bf93a51dab3b540814f3f83e24f7a799d3410a053246a508c9115ed3c4e04c8f129e0301842714ef581664cb229ac5350ebd3bb60c583669dd301bc1284c4b9896117c62e4ee78d7a4b746ff4e7181ba3c026c9c7a103e239c2393c3a3182e1bc236dc06d09ae0f7a348c4f7093916f63c1877b1dcd070e3298651219102c634885bd0162070a307c37307022edc5f685230d86158a0e1c77b03863cfa2f0c7a103e20d0c27c83a3109e1fb477a41c39e663ba40d68beb00e20a140318ab104561e841c589a9135a0da42cf857f0c521e240f8834309f20e8c87f8d9321fa213c42585e10fda20ec411816b1dde070c5cc8255056a3bb42fa82ff22021b6c45487270cce4bdc3074ee996c206b45f58ee917d62d842f490fc9e670a347994f3f978a4d047698f3997ca11b45284f338ef62d847998bc526823b4c5f28a5105922e643218eac9e672d84558833f00f23e22797c4f717c93ca6a4c82a09e4f1e5c35e814b25d13c66893826521a92b160078ac497b72acc5f384eb17b53c4e0d380c096a72d4c16582d714813b6655082cb15253b262c0857f1db13866959823a96a728cc1688b52816316f43bd80b126823b4c764828d050a018c3288e189e23288c2388aae9c3302040228e190b813b2604386511d913c1e519807914453b2687f8f9504f22d7c356c471146502c62de86ad01613ac655382cf154139c6a5894e307451ab60d686ad0ca238663298e189c172f1c1678335173608fc5d646ad9e320a143568ab31c1608fc5538e0f866e2a8a356c6ad1c17170478c8651259e44bc73886e316bb0b3c5cd46ad8b823c64142823f0ca24b3c8978e710dc6542a0d6c77b0f121ab437c40b18b7a1a440588f131d923c4478c40b19e261e243bd86ad0df63bdc7518b5d05fa02c47588f0681631e0c3bd878906560cb4707824903a6072c1b39365016206b41c384ab0ebd2d763c4877b0d5a1bec77b86430ca243fc82c81611f2a2d7416a8261177a436427e93911c162efa5aecb5b09fa36647058b5c9d633ac478cc65121fd3ac619a833916b13a3e10186129cd70d6415145e580f22d622dec6910b7a3c642f289a9135a0da43bd878906e60e041bf86f926824b2c5db8bed163a) (ReplayFast.packedGroup 6 0x4040818dcd027606dc02094c4aabf076c081555b8c463a5aa66c9b5136e1672307cead0492183ca5394cd14a218dca7f54cd8492183ca538ead1d1618dc23394cca96752cc5115507aa0e2f1a4c6d42514a9262641d899513322e84560814b02460c94aa38bbe8d872c4c1668b0c8c1f3ab43078beb14a62f9c31b846717a1183e756824900021dec31487890c1e2f945278b97134a269c557863703de0e445608bcd0aaa4b2c1d581cb03fa2c6caad8381176a2fa40b887970e1636d45d4814b0d7a30fa307cead0c1e2ac4511863708ce2aa2307c77b07560da496581fd03ce1e7c2a78ead049200043c484f70c1e29445208a2d0c6e0e44aad83811492291452a80d302e21c2c2918563124a22640a594371485183e27b877b07564b2c0fe81cb03ce1e7c75680010c1e18dc361833d1312119c5d149898f3e13dc30786350c6e18cc3c4832d05d6119c4cd46c39d5a1e7c3bd83ab2596079c0fe84f70c1e18dc361846716291b0e756879f0ef60eac96581e703fa13dc30786370d860e042338bd28d873ab43cf877b07564b2c0f381fd09ee183c1b481cb049200042918563113a22643f688432abe556c361814b01ea528a361c98d173e2624361555f8f1254fc19682df1bbe0dcc4c982eb1581183e1b489a9135a183c58e555d890a137aaadc77b06e6555caacc1c90759555e319878306c60d9410b82ef0542008c56055558c461d7aaa9c6bb29c9531e28086af298d2e4e5c98bbcaa5f164c3224c818f060de4640952f0369554624484190a21553e2fc862697270b3c5c9554b82fe0de499dc2e706c54ad62a381bc9d5b4ad43bd90d504923ab4235933aaa7f084c10b832aaa5f18044cb55278f061deca8ec5450ec543262f186f09d5b432495a4d2d859e2c3234fc63f1a590926124869f0c721dec7569109a1aa2f92756c63922111a7e31c824900022ac431c89ab135e4d643c48ead17ca54745f585010d3d547631c8ead17ca29443218bcf135626bc9ac84cf2a3a2f64a5cc4f103de52e2a8ec6430c821e2427d95269d5b18e43218eaca5cb0bbc1b15223963a0dc45f644cf86864d045e242498ef6133c86a8249099e140486c863d0c8200043c4869f2a5d47ae2a093a88d3f1a7ca6350d9840a4bd2124c4cf21b2092275fc52924450926a9f8efd2a7e3afc27c953f1dfa54fc75f879d0bc6190c97280010c8218f4a9782490f1254c4a8691eb2a3a052c05688e111b61fbc41c8dff064a292caa3c2df2a7555060bf8a90aa3b5474996553fa682133a091c8dd029e1a2c091553d89fa1beaa9dc7830f1212143528688aa6b1cdca9a553787820ef44cf8ce9131d54c611f9530aa6b1d845d7553185d60caaa97d51105b254a64ca89990b39549e242815789be136c0ab83dcaa4b0f041de84daaa1b54cca86551988720402a1ec21707821a1c2ce5417890a138a9cac3c1090a1672885d43d119308fc4644927924e24a42ce49b1936226cc2ce499b933626742ce4ec9934a269c2ce4db585d60cb237bc3370159092631c80011d92384c5c4877b0f12442c4d79359272a1bdc31c8ab1178a2d8419f81f100f2190c5e78beb09f23b843d0941717b209249bb8baa849318e45c489af26b24e543c4815905d60cc412480d91b694fae01f8084a72b18e49f5510b9d92190c88582d526a136d699a95190109133e1539394829f1b140a787830f12220441d84ce97b736d45ed4ec9875e3b22a8ec6bb10fa236c3785519807e336a764d3410c723b2278cc69d28893b862f18ee08def140434e86f6971308541098b888de71bcc78c544fa55e1382379c2710de5133e267944f08ea0b7c34446f384b2454a377c6f30ed61bbaa88c90f12161672a85c37307553bee77d8bea9b83370413c859aaa0f294c1668b9aa94f529c52755058a36148c28e8b13178202f40c081b69043208415a550388be2c52a7fc45f149153ee04f82a0a9c72e745b282c71791508e5f4880388be2f4a1a8c70b06a11ca6a1194de8e0f538c28144798e5211e2119c7070466200aa7ac111117553be24a84e2a9d70dc458d54e3890633a29cdd3d327350006a508000a99b2ef4a61c2cd172552fe5df94b980ea505aa5bcb9d059a2f22a59caa1059a2a9aa53cbc3059a2e5aa52d5190dd95286310865aa93f527ca508a47058e2902a50ca33293f549c16982c91721523e1739304a91305641985409840a4f2a788d32d14951d161bf9408816307a43cb852309ee508c3a240018162000455840b1800202c43bd8ed326823c42a3dce7127c14ca60a587ed11ba05ac13e80ac9e8b2f9c19e8ba89e7301c41434ead9d5a294275bd3290ac500060589341000251ec79c400181624d040008eb716a63b263218a6c800300040588eb7040216042bf83af0c8a036c7648f45007e10c4042946f80ca115a75bc0010b6a51eca3794451d6e190c537546fa8f602c400085b9268251baa3fc3e3221951bea3f946f290f08ac142547f850a08fc2358a4f05a22e5aa3dc77b1da602c2a37c66108de290a9ddc1fb2775517e2958566a8bb072428a54458f121dec37c543389ea13e465252ed86860cd461852d387da49ba058d2ed178a00040588a51059a4b4c5cc5417829a4cb497cd2f902d502c62da877b0f1202c437c8bea81632ac42c0857f0ef602c4a0b8be4816313e41a186250162)) (q (ReplayFast.packedGroup 6 0x2a0e0fc81ed03e62a0aa10cd5710892c965928b36a65f368c5ed52dd8ba60f6276dc2030ad52b660e58eda957f2bf456c82cf157d49f60378d6298b71e2462d4abd95ee2af456a4c5b89c6505c1e0869e96732ce428f8c5a957b0b3c55e5275aa4a513a8a8c1cb2ac944262e4915098a72b540f48b369817302c1678c56980f314c60350d98baa0a1a592cb4b059e2c92810c7830f12165c344848d004d3f9e2c6952e9d171e443c1878f0ef63a2a647c5e31fce49f41f49274981f329462f82cf181d314e64782cf18a53c4604c809703c928e651d845f14713afe03483dc9d6f18041504ead970e139c5c04e9d81420792745d36b04a9380617d83669b1b17541454c818392508260fc2e715222f460e9832c977f30f42814b958a5e144258cc53b29ad289e0e5955e90070d0c40145bd8c4616f24e4c51f02e624924d3c07102d5267e29794c893370f04a648a0e9313148c75b8e009263006407093e0921b0cf41a18c1e92130beca9d48d98092022241fc5990b2e0bc41779459004d1f4635186f78f061dec3b084390ec51a861bc82ef1d39198e35186888c1f24c419e89c88247048c33186350c66000430786f70d423c6476446a18002048c33186350c6e18cc3bd87890df21a74350460f8002048c33187d11e32198c31a86330002183ca9447d18c6a18dc31990d9288a1a743508ec88def1404a6946a188be266a331cead0246000496e86a10cc51b0e10185010c251a864d789ab0c7e18ec78c859c8cc71dec8839108899f0efc21d432588da53fa155c01d07b9092630b80ac846710dc32d414f842608441414123829e048c7568ab10c6e2aa43bd90d508c6288a091c14f04921dec091934121aa541a091c14f02464fc475682490ef605bc74591eb14a105be1bf93468247053c756824900021e2415581230686133ca99953f17222664589863707222b040f48bbd134e36d42aa80d3028a05643e88bbf11024cb2091c77b21aa20fc31b824900021e0c3bd86c303d205bc29d86b50d421d8c3d0860f06d2159c1d184e509f6213c44088d902460b347888a4882df092400082330f2e262427c81e90f2e0dc41d1884f11ba2204425860f0cc618dc124862911b2048c1668909121a2924521855501a61af437b94e50dda168c0b7412390762e340a58123064a551c5ca48d98c1e1a942cc859700021e2417593051b6a35c40a284751e7e52b446c498983d218dc5c8899513322ef452383911582034c4d384f90c6e2ef42aa8999132a2b044cf89891742052c3e849a782da05cc75f8bc0933f0bac98294be91b301d4525483f9d5a09243bd8e8b21aa2942401c14d0d7613e40f887a106e2236479f884f110223746c6460f8c6a18cc12480012a22183c16689848d871b0c516460f8c6a18cc12480012a222b042a4c2cd130d0ad60e5856c846752dc52a416f8d7a052c1c8879703d220e43e788a929620c940b7823285574d040a7cead029e2ac4557863708be2aa20a7cead029e2fac5f3863708be2f420a7cead0002053c1558be5134a269c15a42ab829e1e0c3bd82ab070a1ad42a442ab829e55843078ead0002200ca86883f133e0e2c0f9854f1d5a09245cc8b1d1756052c35a952706d20dec42a8d93176e212c15581710f9d20fe5e286a1932a1a82401cead00021e24a9f8803107e267e35a955a91574cbc1148043020120fe1a18789049254fc27b8ead0f0626bc7778b1d1aae1ad4a9383691d9e146c28f8bdf2892211403e80bb0201200e5e286a193320ad63508ac0829f55847568249000218a43c4814f17ca2f0c4d289a717d218cc31b87a1068607c45608bcd0aaa0ad4aab8bb506da0e8c42594e50d7a1aec5d48bd702b236d215ac555178607c41a187a117d22e5c3c1862916360dc41d1884f10a2212c41d8823056a2ea40a586bd064a289ca7282df02da05cc5da8bdd06ce0a8405184890a310ad606987830c521e241758db5065605140e9822b144e0ad40b8828f06ce2ed20a7d5610c1e3ab4000878303e613dc0a783432a662f145e4956903f60504aa59552829f55843078803029e07eca81824903f6050445580011d5a20fc3cf854f0c522c64ab6898f133e264a58cc79f0a9e262c4c8899f8d7a0db481048ab82fe320241fc4f70f3e07cc5e28bc913125414ab1414f900613dcab08ead000250ac31b942309ee1e7c2a78629133e0e2ca128b0f129a252c0a586bd1582053c16f82ef064a20fc588414f9296253456086a50c5254ec6b88b170912053c4558b18933f13dc3cf81f3162626242919562900755843078ead299a55ac31b88030f1254fc3c1954b028207ec27b879f03e6153c00086292aa655b41e083bd132633a41b6899f10aa1aeca72884aaadb07ec09d55538f3e153c3148995133254145d88ac10ac60bac44c953b2aa555ae0fd89ab135e04eaa81c9b5136e04eaa66c4f72ac2183c756824900021e24a1586330c6a540ca7189b5136e53346da81cb03b605440828103016a4a9aa81c63709ee0004ab494252a0555a627b879f03e61e0c3c4899513322c4c560852305d61a942b1953b0d1222745df8475110252b2704c3611c120d8aa15d42b17894086a729020aaaf05fc1bc9556aaa7554c5df5567830e0a82350c6a12ab71e0c3bd955aaacb076c0825563913a158aab0c77b1da6183a09dc0bd0a8e) (q (ReplayFast.packedGroup 6 0x16cc8de4d459f6a09d47c34cb3915e3176334869898b73e5c7c3825b1f49314e20283f71f51312e8df8fb107ea4752624c3e5086e30be0918c0e97ff31741658bfe96cf2e141678b66983746e46e790ec981f303c1fc84071f51303e7da83fb23712e1e5c38fb51f560f9c7d44b87a9220fd420091b096ff3ab427684f316fd2cb68a1923304d63f1a54dca9b09e613d454f4a9b953613e45c34ac995923f3c1fc8fcc9593101c1fd9246958f0cdc5614abd8b5a16848934abb9f62101c8ea4a8b85723ada53acfb107f646d2056c0ad07c928462f993c49417023ca9043e58f061dec35a8e9683cf079c50591c307ca46e2505c3f107fa46c24f5d52923720f8c8e1483f951620fa4f4c211044a009a4f2c33d183524364868ad693c754347078ab2921353bc28148cba4920fb492e48c787f20fb490a483f9506314a3e8d44f1639195619b8343159119166598c2f06862b1a307c60f13d518a60b9851f1975123e1bd951c8507312c2358c48815b02b432186410506393c03e8b8927c61e24a8281230caa0efc1dd802317a2123c513843d1f96079a247c60b0ef63b4c9f18623015a190c14195050caa1e245c4807d0c82393c0118bd10c8a0efc1e08783017a10e42888a8b0d6a048c32186411c9e18a437b8369091e0eeca9446558506541409180ad0c8619047278b890c4a188c9f1878926b21a8c32a8a27282e2f6c2819433246d195603e80d917121e443c1878f0f1202d407d92a7107e047c3444283815a03645c48625020210dc05a82828c8b278c4f4846513c9123e4658a1112c2282c28f937a85070a0c1cfc3bd1a8d0a0e32193590fa20dec9f0927d1a8d02b6056862303f60e1405e854b29964ef40be817b1a8a3f9c55e92a683cf47548df83e7236902b6311848f14ea0844a8281230bf219142e9877b044a0a0c9f18ed30c161e240808a2715a202b42708bdb246e1ad4a1940ad820201c45138fe727c618a43c484e50a061ad4a9384e306d24da42418495298a040c0f3839f0caa5444056439f873e520c91b448f94ea084414186250c464f8c3bd8ed30bf21e2406d863f157604045138dcd0b3a231c56886a3053e54140918909165a2f6c27084df08a202942474b2d8c46405c8ca943326fa19548d393af165a0c1c8e9819920dd242635185031212549a5dfd1d507da46fa1cfc629073e48dc42887a1113e2efc59f893708d6117c63a4bbfa74e54a44654a758506289c2fc8623157618943c48b0114e9123e2ce848f254d198e80b91d521d64574206c5a722010a0e312862327c61e443c7878928ee10dc2188439016a02ec55d82830422316c03d80fb050203e49539505181e045c08f81230cc61a7c6b18bd1177e46fc8da91c72276474c837915d2306473402d809500761032331c7830f12198a62dc6230bf2363432287890bf2188c55d862522a22c0421880db08ae316c1454283850601ec3118abb017602d43c48d55108a29d25dfcbbf098543668ea83f923690a0e31180bb016a10c42fc90d90c8a036c22b82830426508a3d2c7a5074d53362708bda8c1f53341a1860e86471af4191552987da0fe48d854b7985a0cd457b5433a32a475437191d8a74f32946168af7296e052ca1993a6918f0dec5b488c7042e1a7aa88c46b1789231e1bd82ef16d11956631846b18bd02b656a8c1d067a317460e879d0bc602b44638654976b2ed458d55058ef61e24a6dc6a90df14ed627a8ab291971e9432a88cb2769513e1b58bb6976b0dac5da4c5ba89e316ca1653af8ef61e2428d87570df24ebc428889f270e2f9a698c0b51a612c06a9f8b0095f754fc0ac932b1b6a2beaa41c343066e520a5b4cb692ace4d9a62dc2130baa3a2c322806f18b54ebe54594db2a0a307c9be93af276a3292a82d50d1565536e1d387a517d5520e563846b15914fe627994ae95172a0c0f881eb15154da62438502977f140c0a98bbea4eb1c240b985210a192cb65968335151d21564298854985f32cc6175237a7f2520c6524bd189ca2f424f5c9eb128937fe27c8dfe9fb705040de4d4b82824ad262ac79709ee48da608c539088130262948fda97fb14ec3b14bd1a4ea2f6a59ac51d166929d6146828500c63a2a532c2e717a20d8a530c2ef061d297635e83370e4d296ea1e94da945300fc0404a25945228941a1833d14b528a65328a29066a297252bc1c90ad90b461688a6114ad0b4653a82d1059a315253acbfd05b23022530ca61059e29d252ccd4b14b2318c1668c1094b329649b44d4baa0a29fa531cd4b14c5541652c8a64aa07072c197550185d61a22475c65311d538ae3358e2aa99b183c19b892c93d727ac19a89d2a5270efc1dd843e9f2b11ac2308ae08e53148c3944c958d460bac1884c0f8f221e3c08e93c69817061c7ca4c0784064eca576c7a507452b46140832e942719449494943942613d44a14abf842e04849534abd8b1e16543224abb877a5332274cabb157e301c55e84e915d92afe55d8c0f192a2afa55dcc0b180e2af42748ad1059e2aea603c4f709e2301a605cc0f157e13ac6054feb8ca619447f554cd877e3f9ca5fc0db08ad52de3cf87a118b91c9e3d08726a8b32b2419b8ad6a5db4bb4a80544f80d63a2aa15c48709bd508e1de8789050650840378e8a9fb3508c20383ed1fb1508e7f283ef24f54a4632986512521) (ReplayFast.packedGroup 6 0x100c23e85510a9e3d0c2078d351d2a21b478a84271ea212bc24a8d791e560664ac188729d2b100c7a18e9508f9103e2018f4308fa103c74ac867116221cc24a8f2a881f10d47a8842b1e2a100c7a1847d0aaa1544207857b095e12546bc8f2b1d2a304a798c5fd0b3921e643c88d4882f15542a880950bee105a6e9c04300ca17246e9828101093bae334887310e2233c6018e788b3f0f1c2cf4e9590e2233c6018e949dc717cc6be92b70c19372e24a8eea9ab335647174cb7885e3b022cfc59f08f921b62aa855110d921ce2a885530cd211ea2cfc5870b0a167c2bf85510a9a154c43983fb07f20fdc1f18ceb196e3cf477c8e4f0db6019431784d31e4a19a423d88b110b6372c06d932525e200a401b8d731a5e3cc47714dcb810200a499248738afe15442a98ed707da101c2018ebb19aa3b2c032862f09a63b143348873010e020412b80290086366c23d8dcb0f8921ce76b83ed1d76101c66a84031d9615fc31784d31d8a19a42aa854f01ce38bc3298f6510e621ac2394f658aa2154c23d4f5f81e638ba69dc5510aa619a42928d3b08f514962a8854f0a493d2698b86690aa2154c7a44f55813a009a7a4c87108f53cc678880fb14513c5e10180808a4b1cd42924ee3804e03ec08b4e53812e02749624d7d8aaa15442f9840e9a7309d46f6486d8122104223ec47d2aee3b8a23ed5751afa21b469c8e531e9255fc7b285550aa210ac24a8f171e6217cc207882f08f9394e2018f5e90db55d46be8f5510da394aac1cd3b0a4d394eaba8d7d2afe3d942aa854f1ca53d562a8854f1162224c23e8f3109363d54ac0c1990a4d11f62a88553022211f2abfc5550aa2153c21b8d39086610a47aa8f1703320244293841125862232abacf5f2aee3b8c2019574aafb072c26e557b8f6e159a729ce532af611ca729c6511ca555ee0798e52aaf31edc96c557787f23d7aabac4af1e910b8e33a82e2aae71ebc1d555718be61052ab7c3970d9a1e4a773c4f91dcd55b631c8136aad713e418c546780de519aab4c3850ecd559e3bd845aaacb1edc31b856d039a116aa33c5db07b94cf699e8222a1d71bcc87544e18da613821adc35b28cd094e15f92c901c2094a341c6cf0f261a0c271467b815620a43ea46798cf619e43c955518e325542ab1c139027e4e32742c3710c513a0e7428e8303c943263d381f9074e213c46e86bb2191558636486c70b39557e3da931889a30f2c268555d8d7613c4378543b840650eaaadc53b0acd218668888611a19555e16c87a4aaa718dcaa3c7b70cbd44660a684f1223151a60f794688847108c22e48bd868622f2999ccef1c7d433e36584e098a704fc05f81bc94eb314c53a43e5a6660f9413a8269219d54c62fe8424aa5f0f6496e95298bae1e4aa93d19723361cd48ce5521a85a0b0c32192dca28b5384013938d00c60b0a12cc25904da4512a82c1f50749537694492950a0e4a3a3efc59729b903de0fa87df01ed53762cc94dd004d53be1df83bb0b261614313843aa92318ac45442ab8b1e0aaa75fc58b1d7d2a162628a85097952362bf85890c4d020e041805f00ca116a999d1992666438a8ffc5e923fd520e2fd8626a89f15143b3544d8eee1e04a6d54238f061ddc32e538182524e02a0bc16301fd4f9e3d98612826f1ec432f4131826e000c0984b0586da2c125bbc199033a41aa5b6cb0716ee0dbc5b64c618f461e646324b37966e31842908c5896e3326c653852116952d9e5b88b66918f231c90d83e3244133e60198cf89ccb18047324f878b663e1a9efc6cf2ab93bde38a8ef6a74f1ebca464db58da236d2995c6d12a613c0619e93de9dd316b46fa46a18e361a8271cc6d7265514de2ed8ee8889b1c7429b40cd8aaa1132046c08d01990f3e1da83ce98935154a2641478296051a473d45527cd17560328f0087cb44f412d90ec815b02b41f241e78baa38e2056d3e31892239c056949323a654140918789274e2394a0b8063010a01140f3541791f20cbc01f8a2683cf175471c81e6a74f1e0c3c7877b232a438c8cc8bdb1536097c89988f50baa38e46d148e7a7c602b49d38c492926239a9dec30f0eb20c52473d5050bf21e248e388e511ce140c995930505d61754312859ca74f541462480ad0f124e9c022808527c612540328061275f138c28153a782464b42999c25f22654b468cc83f9231949f61f6918ea4ef1e7c2b15249a8661b9437391e2a42b004c00d8084a3a7010c8a151c7802a007404251c180ca527289dc0651ac543ae87591d504be44ea8dfd35f087946d6a76869aa363476c1f691c09d2f018c74b518383a614528aec199026a002c0545135a26a46aa8a1c5b9045144d6872825f226944b61019332981b17541274bffa32a48cc13e8fc696e32ffc16382d518191c06380923296cf2d9c5b84e658baa399286bcfa5233209ac899506f8af61a4a82ccb5915260d0c5b14fe7880e48ca5dacbb517853f368cc918d08023e927ccc07902d5328682c8ca09b2307c46c84f9384ea43aa6f2c0951bc93e161a58b108fa31f445e24c4998920402707c4350ebd097612e8e0f1f263e141348f889c1f383c13a825b1f41383e7078fc884bb097413f826704e6435a12ec25d21a209ac87e425d84ee09748a24f878b5616948964ead8b4e16b42d992769d2f17541284e0f84be3e626c6d2d10b62)))) (q (q (ReplayFast.packedGroup 6 0x140403a8c8b06864c722cfc18b0e420d8a244c5b50cad105e24484171dad15361d38c170dd5103e2dd840e89130fe42a6441f8c7e0f4422d440f90e60fe44484185877e16d4798406980d23b2c2018ed680d30fe41fb8f3c805300a4347806928be00a43478069030a1de4294946b07ab072c2b44185805201a434785550aa6061429485670ad21edc1018c6d08de299a0c2c0691a561a3a0abc185004d01a62a7855500d227cc2a98c6b0052103c1ea841f0d9e055a207c68f0052103c3698f3d0c2e101467580450a5e51ac0e98c48883f153c2aa806913ea27cc2a98c6b0d1e167c38c859d07aa107c5ca43d589061a3a034ca170d1e120c30b8029081e3cf43478419142e1014034849b08f901a634784190aa6153c4fe8a17081e167c1ea83df00d212221eac3c10c7e0f549628ceb01be01149f24a178d1e106450b448989124b1250bc68f0a5e114a45bc78908b51f0619e8ee68e4f1dec37d471d8f5a556a347c531005214e42b482030052103c79e8617080a0fac1e48ceb28063be230bc029081e3cf41fb8ed68a63153c2a88bdc8a33115422b878903b6138a23ec45508ae1e0ca1a44538a22144c3c1943e80f3062c9ed40298e3a114c2aa85530a9e00a403c847d18d631fc24184918a62345a23ec72709fa167c229871d00f200a42a7934f08fa4b1422a81d5077a144c28c8531142d11f603c871d269e114c3c18b9480f31c7422984e5081e15542a885530a9e321c63984fd15e2327424892c50246392a014c71d08a61394207859f0aaa15442a78727005231cc27e8af1193a01e45c1849108ae134c23e44918a9e15442aa8c73039a036c53c846f00ea326c2488343292a316223ec54f0aa2281c2aa8c73141213943b68457258a13543c1863b0d3e2bec3448c2b05be0c6430b8f008053167c229871d0e4e1394207847d0aaa153c3e089f313ea13f42418ae118fa01e43478b790a5e144c28881d3031206143c0871909c60f5c01389e91e4a36dc0148f488f83114c39387c1258a11540ea84d30a5e144a3e0c4530e4e1e0c2418b948e4f154c2a7871d17ad12262a9854f13fa15546358551190e27fc3c1869f09122e5238ec5010e3914b63d6852c8e3b14e427d87c108a6342c22993b9298213ec272840f0ee615540e0855318de30ec6228add06861c9c248836d00ea31c49f18a668a5b14b452b8ef68a33115496284d307a2075428c87198e321c742ce488f8c6e4b12292c5b10e723172229c5550aa6153c4478419116e31ac229850118dd114e229840f1e9a223c20c8553116e15542a78c6b2982311427285251e4a2b7424a83431dae0fec24848b7911e114c2078f4d081e120c2928f2491271eacaaa488f88a6103c7a687c10a4a3c94269849510e73be41f18ed68a4b103c23e8d3b10e63d6c45884290862216c76b8d2f0b5e37aa03cc0790a4921ae06d845a8f83103c2a885530a9e321ca608c510f823224a6b8a7115d221ac2808c8a90d713941a1807509211f062a985510a9e321ca608c510aaa31a4272840f0ee607043e08c8b08de2ba4538834327c61c9c2488c8d00e20dc46698b408f8315442a78553190e29dc2378a708a4b0d14248445388a6109c2078ed689231dcc0e081c50eda4b7a229c4930956103c23e8f251ae621cc4588c00882f0fec675440f8a4a114c248840f07f2105c6898cb707f219342aa854f1afa218c203886b19aa11cc032803f0f81105e29284530922105c23e840f07f219342d185550a9e101c66a88931b36374c73c86e3196217ac44788b6996309ec717489387f2224c2558d5a91270fe42038cd51126019432685550a9e2284407886f0f8211ca449c3f90c9a15542a780411ab62284407888f90de3d7c239452588a6129c20b4453882e114c23e8525092a3c84334887310e2233c6018e888a4b11f42d1840f0c9a1cd42928893112a22fc46a92fc88a7124420b847d081e0fe432685a319623b4469d87351d8a3b8c760840708a63352248c491082e11f420783f907da3aec7798d3b1b95124620b83f907da129c75d441788fa103c1fc84171a06223c2488d3b08063c72681c4031d95223e20b840f08fa100c78e84271e1621cc4178d7c8923100c79b441788060fe476584171a4e124421a8f36892311f420783f91d9619342d187351dc610ac785441788fa103c1fc8ecb0c9a15542a7849b1e6e1494447886b1a0611ca207c40f082e0fe476e4417881e11f420b849108620fe41f684071d76335401f80651dd63b1426987e31b32174c68ed2c501b60202436c049018112462078491087a105c23e83f91a263b044368867116221cc2498ec491230fb475d449187f211f420784171a260fb475d84910a9b101c66a4491885a3b4465885510a9e114c762887310f621d440888910a4e06740cc8e9f1ab60c1c6ac8d9a88a701942a8854d0aa6153c26987e31b32162c20c8453190e124408f80131e2d105e2078403082d340e0798e40882f0fe4765440f88fa15442a78403081e10dc2198429082e349c79b8f0b10da219c45888930a4e21cc0cc8f1d094635aa20bc47d0aa2153c2578495082e21d44398d211e423c146b2886d0332219c4498526882f15542a885530a9e219469a8d1d0822105c0458d0328ea385c91393b918e613ec6344d35912221942a8854f10da3c3cac08d60881f) (ReplayFast.packedGroup 6 0x383409781f99d4e07740f081cf03ae4ccc741412f8786015c0068f411a4a0c2418388150989016674186fb15bd00361a78f47001a399c18180579b9e36b2006c34f1e8e00347068059103e20cc02b8dad06123a9c1a580cb03ba07840e781d7061a35a4741810f06360b8202cc00d1c1a0d3c7a380571b5a01641848ea680b317d4065834b18ce0a4202bc00d1c1a16ac01e8057014e0f0c10c8239069e3d1c1858ea70696016202bc00d1c1a349402b8dad011e00dc2fa85ab2746203c40587db263602ac237861080af349401b800d1c1a0d3c7a3805706123a9c0cb830d1ad1015e06594fd0fa64b046338db2801b003401b95171a4900360068ea707320e549718f09069e3d1c2d580572a2e3494097830d1b5904be04885f327464f1440787db015e0dbc02cc4a511a23c6a02bc00d1d4e0e641ca92e31e1235a408795171a4a02440cb8d33015d00361cc839525c60d3c7a3860b0786545c006850b0eb6110a006c34f1e8e0e641ca92e31e12032ca8b8d25079e35a40068369196a07740f08389039e075c0c781b70eb63a0c18d81f90636043c04880370be616ac1d9820b015e1f4c3ec87dd020e4b0c40287bf0fca210446182e1082a3434386866f00b2015c117812f1bd205e4318815f068e4ba2006c399072a4b8c1e78d69021e545c6928369069e3d1c30583c30196110c3ad850b001a08dc11a81f8801b0e641ca92e31e12024401b85ab0766032c105800d10be4c920fcc51b072a0e5c1cc839317e22fe45f985410e162fd40fc945a8a170e541c98386879f0d3c1858f46869f16ac1d9839507320d3c70692e31e1217cca8b8d25006e3764048885710be216c96187e9115e105468687cd1ad221c42f980cb041632d41c488591cce0d3478d8669022211fc62e850b079e201434b81330d76446439785cd25712166083820b0cd6043c40287bf046e32b23e6c8110196082c9d18dad0602399c33588050b923cea1a7c8590bea16ac65a80cb071235a43e68dd91b9e0d3c6d68c691ccd1f366b485f50b560f0c65a80cb0712069473392f1069f043c335803b0766082c42b885f10b6041c40287e9012622bc65682e50b9a1f3409986970d3205c41a781e91e4d21666e78dad0b56032c42c93251c7e0aa495f92c1117231aa42cc859263631ae2fa92bd060e3a9a634c5f50b560f0c1d980cb04160c041a681a51ad23c6c01b808f1bb2044433488570f7e4b0440282351b65318e2ad940a98b303649dd499f8906267a628c68105f1312606c8cdb0f6e535c21c865c988f118457244598406027422c877b0f2218fc7588e8e95fb4bb457e47fb871e052c3fd4c4583a60d8a61ec79b02e6148465c4c3b8da20bac1984c2b8f6a0eaa60bc26704d61bc2600c7b907552f5638d92e497971d2c3c94b95981a197a5c1c37f26b92dde14e809f1d392d0636686fe94e316b45384b3b845a47fa171c11305c527ce16389f295e334f40f24ae9887a54c42224ae1959e118456b4adf93c6546a56ec3411ead29e657e833f18c529c601a8d3694d315046bf4a67872e05449e38a578d9a0cb250bc2e906510d1e3cd8797068d08c611887be940f16b46628ee893fb285c3c8877f140e19747168e7713fa0e5c1678a1b97560cd455849fd81960e541cb839907262e445d089fd06360a7c14e8e5d0b22340250bce2d2a1227f4503c39707320e4c5c88b8d1cee0cd455049fd81960aa46fe49e38736278a4f9c333045a44ca448cb771fde066c809487f83c6155c0e8855d10fd21ce08188728ee71dcc07f487f820629b2439c65d14d91dce1f6840719cd1dc61f680fe8edb11ac5e7473f880203fa375c5b11436317235bc66909010a4e70c82928d571ee432c46178a6e0394a33454d8a4607b4a2d441783964b2a1eac88910fd0716355869d0b390706560865e831307b49d640298aa20f542aa8029179501a617f93048053185c29594c100d2139430b83d500521a2c3b98555038207143b6855309f612b42808c6f188a2b741a1931d00e2105a034c617005201a42a6852b0ad2072425081888a9b00a403484b30aaa0f542a886170ade311c014868b0ee207043b685691afe159c1018adf16761ecc3db87ad14d231dc63a8c7905b20d0c1b883a70a9a1cfa0c4c5150eee159a0abc18902ad1a3e01f8f548c2f0f542aa854f1799103e184830306c50f5620783d50a5e510a298c20107510f5629885510aa62f542078779005213ec03484fb094212cc1ea84de8a9b00a4345877303821db432686510a99122629c8453840615a2207c40f005212cc2548068881f00a4347840f07a2122430b854f0aa2114c50386a51412106c35b859c881f00a435286170d1e114c2a8854f081e12245038a0900521a7c22d81db083616743698c3d09c1103e20780288913185c2a7855108a6281c504868f00521bac244851908aa19f434f448980521a9430b84530dd6153c2a88a0714121a7c24446eb805216ec37544898a9e114c30b85510d1e0f445038a0900524b1406d8a7908de326c244859d0c364b62229c68f0832120c22946eb8b6a10ea367c41928811a3e34786170aa2153c2a98c87083215442a78553190e00a42298497094201a2347c6170aa6153c2a8852f190d185e29c856709f6159c27294c1275200a434587730aa207040e2876d0aa634ac5388c5115d2)) (q (ReplayFast.packedGroup 6 0x1d9a673c3bd077e31b24cec99d075e2662624c6391891283e6448a0f12c933762a2843a98bb02b49d8437586ea317266acb83129933165c18952933b26644878c73133a165c2c285930b1a4d042338ec8997f0dcc6004cb9915a1af435d8cb7922633a448c491b8102351a481c90318d6246a65ac3bb0782050425e4a0f941e2862658c3bb07821abc25d4c9b92a633a44ad4c8d83921ddc1d64a0f8a3e283a645d3a70c4d0dde3d783772ab24d9a644cc890a42148c5044c8992be14744ae4c878d96549263ec2e7062131e69f880230776005c1df80c1087931de35a84ba98eb141c7f14491877e0f042484c738c860ef41df80e508b931be0e981cb0371133e1dd84ce98db18dc22a4c6b830251522a4c549121d31a63c1845c98cf1dec2b6476981ca1da262ec9bd272d30ee84a909b0a0e425a61cc6cd065a072c97a417b82f604e40dc4c358d760d0ca5684cb0dd930260fe837f03712fe682c867c97970db43858cbe90af3d9c18b41c183822f2c42b94672556523ca254bf597de509458f4bf38c2e4b22169cb1305a628b25f8c06527d52f2ea1694531b312ceea298d6305852c9e3a887490f252bb621692c4959b16d43ad496f85ce295a42bc1c100ca514c6b182c301b2021a0e0c1c1010d1eee591832e838314dc3dd87cd0cb62b3429b88570f761f3409181c10abe019404280450082471c90a93eb077a036c11c93b30bfa289c32f81fb0f2a1eac576896f18762c9a576c55f083e140c9d0842d15092b3629b88570f762b340e08065010a01049f58d990f9a157c0918dcd0cbe1eac71c88e50cfa151c95847bb824601949f5839304022cec3dd85d715d92cee0e08acd02461aac597c46b16c12c9ea50859c9647175c36b862e8f7708045758b230f7615fc5764b2384021624576d3b31c9d1eee3dd93ed0c4d1eee3d78bcb268507060328085008614dc12c806527d607046038b5e83832d7c03283dd0b12175c2c5857f1b32048c8e3853715d60ef40e087cd07261eec3c9934729260dcc604872283831edc0e04acd80ca0214021853704b128ae3bc8ed294230db4a6f496fa9c6239433e896f178e2a9c5c88b3b174125be1638b9b161a2e5c9fc942491a313f4661485b8f52536a42cc5d70d9618ba132ccdd15d9096612c8f6304c9215e42b94bb1ddd215e3d8865f108318dc89d481f84064f9a40dc97d12de0b3c4b848158bf217ec3c947cd8f9a3bba3f2c4f702960cf4a5147d9a84a28aa3e6ce130ecb048c156475ba6b216742ff92c8830b1b7c0c2842d09791cbe3bb86888e1b080c2b4843902051b7e21684c48dbb17e42ff93b08cfb2a4c5af8b5916062d8c5b284f7284919be2b485670c2b07343bd92c88c231b2ca1545cd8f121dec37f45259d5a3e1c88785a12219142e7978ab088872f1c75c8bea879f175c36583e086631b3419840018002553a1a3c5ff068d08a61408228876719ac172426584b2434413290fc87131eac32f425984e209620c2c67d03090d3e3bc87890cbd0a561a58c3905290d1e70b829f013e0b0a170c4f1029a4be488c42ad81b20b0a148c08100860a1211cc0db111d08de2ff8cfe846b048c32c42319e0e01dc03a8a92845f1b5ca4442218e3e0d9a0fcc81b10520b6a097c7e70261016611f82c280af0cd4a07400d819607740f081cf03ae015c733834d1e36003479a80591d4e04bc6b48301060a36b47418f4704b614942d8815f91ae204410e412f801a015c733834d025204bc6d68303097d04be02b8e67069a3c6c0068f3500b23a9c0cd8111019607740f081cf03ae00e409a87e5101a3a0c12d94d880b3015c733834d001a0bfc17e84be801b015c733834d1e3632d406581dd03c2073c0eb839707320e4c0978f470cd2003475382fb05fa36b46b48e830b6200e4088825b043e1baca7988bb101a05740af8221115e120434b870902e61b7c36e833d06862fcc1568e3e801b00344fe8435001a27f46928059025e3d1c02b8e67069a3c6c00689fd0e6e16a467c8d69060236b42138a111e1104be02b8e67001a27f421a83031a4a36b421984271e8229c4784405988663d0202bc00d13fa032c0ee878703c21dfc0e781d7072e015c75380591b5a04bc1868f471d060c6c0fc84332a6a3d020fcc0cb039e075c0ee81e100b236b40978e8306361e343bf830d0df63d1c02b8ea70f0e0e5c1c98f350ec61ce461a8c2306862b32097c0571d4e032c1058787072a1dfc0e781d7072e0e646b4810f03f23cd40dc819b045e383497195092a2e3c247a087651a4a0edc048873b006604bc5978b2704621f4a117c0cb072a0e6411741f9801a27f421a81f8845f38fc1a582a9164507e66b480571d4e34940cb81cf03ae06d406581dd03c20e5c741831b161d04be048861480b30e541cc80591c1a542497195171e823c245388d2480b3015c75380cb072a0e641a58c67171d015e0e781d703ba078402b8e8306161e343bf86fb072e0e4c56f405780ae0b7c0ee81e1039e075c1cb83931d060c543578ade80af07740f0877f039e075c1cb878d07260162006c1dd03c21dfc0e781d7072e1e341c98057001a01661848058801b08bc73381f91ad204bc053800d1e8254247068395039e075c75381b5032e3e12117c1f900ae0f0c181834d098107e60068f4100ae5424706830703f104be0068f412a12) (q (ReplayFast.packedGroup 6 0x2662029c053067a3314307405383e61e6418583bb07820154261851b0ac6227446e80530fca151c4a94055861604a40a081690296254a029c1f30f32153c18583b107760f0441d805300e6044c0a586bd1e020c64a5881690dda083c08785a304d6172402a8129005a4bbc26187e10a36204c08388050ac635340ba88990c5a5392089c3bb0782254c066c1410a8e130a039c66d0d1a1bb2029c83b061607cc1dd83bd0782014c0b4814b12a6050485183e92155014e18581f30f32153c1d883bb078204a401684c30a36158c44c88a300a6043409a87e1020e044c066817902ee05d447e80730f7d05d635e8f0107661bb2089c3b1077e0f0403c853312aa23ec4a9817519e252c2029c8870a3600b418583bf07824d6c06680790a6625542d5895329ca1bc478087fb29620ac42e2810f00a609ac11d81350fce205a066c30b07760ef41e089cf06320fd4200926c81630eec1df80b1019a151c21e80bd29de247c6738d00819b02c450f89470d16259408980cd1332340ca7740cd8f3e07cc18583bd07820d0c06686ed195e1af44eb40cd86162384471889f10a624dc1d1899b06d62782058c68b033e044c058899d019a253418583bf07820dc4a128523054a0d0c38187090a2224ea066c3bf0782258c1b88523054a1c0c3848511141902c6066819f02261e64345855f06160efc1e084cf0a22283c058899915064e1c44e889b1146237446288530326258c50683710e81064e1858193124216ac1a186ec83270dc48a48741068624ea058c3c1077e14443cc868b0a9e0c2c05883690b661de43dc8193128a24ec490892b12821c2449b836f072218ac44c88a90d761af4355892c83271ee41b483c1077e14443cc854f0616165c2c285930b1a07cc2b188990ce60dbc0c989b1061607cc2b1889d11ba1ee43bc8675195e1bbc37686bd0d56178c4e846ab877a0f046748a6513b519d63bc833d02ba19d44dd8a65137119d63bc830b0722249406180d32542276453289ca8ce7258c4a7895d12c216ac1c88709292116ce4a6868b01620da4011859306de0eb4150899303920d92267c55f099e515450789290d161c0c15283690eee1e642a7830b03e6158c44e889911362374462873d0c1616cc1b885cf875626622d9c7830e060c2c4b1894f072216ac37688a9068618ac4cc86ab12c116ae1de83c10d761af464d44cf8f061c0c3c087990a9e0ef41df83c102da074c0ea84e308ba133c291892112c6253c4ad895903e60e440a686bb0771133e1de87810782074c27181c90eee1c0c345830b054a12f44cc938706e22274490896312b623741a18cae897b0da41d643c586be32341b043b98c6230fa058c3bb077e0f0415287030e161c24382851113ba28344ae893b06e602c4095924524a649641e28480833f1a2c2a384bd18d61e6418585970b0a164c2c68927134607cc38485631136231439e860b099d033608980cd18d605041dc84bd21360c240cf44bd98d614744d143b9877231ac2cb85850046164c2c683bf0782249c4d989a30a3a42e48599077211219d440e834320ca267415043b998d60c0c0cfc3bb1346147449f90a482270c2c2548d26819b1a2c2af83c1097a12c4066836905fe067c50790b920ee044c15287091a3e19ca152c30b0a9a516c0f98920833f1e6418583bd077e0f04a2a851103a61e0438184e3065a15344ad89531242258c0a686bb067a07cca5240cd8f32157c1de83bf0782067c84a90931aa6425c84d852319122484a2a851103e605b40e981d50f021c0c3c184e308ba256c0668958833f1e64345855f0a9e0c2c1dd83bd077e0f042d98a0f2172429485990ad033e0d241dc892112ba07cc38485631132226c46282a50e790ee61de90ad077e42cc1dd90a5078242e43cc868b0a9e0c2c0f68563113a226444d88dd118a0a9439e876f0e1228341f386e8854b35bc39685f30b56373c82a830320ee083c1dc85cb0b9e22a20cfc3bb0abe283c85287990d160c2c0118593140a24bc4aa89dd03e605cc1b88937133a226c15287f5118a41940cf88771a7928162af8a0f07764294011859306da26741529065069641dc181893f9b9e41522d9c3bf078201e4a2a851103921ddc49f836d0b6524fe4aa83710b670eb44cc44bd9a4e0c2e1de83c109ca2854185952509ba1de40e5856b127d0c2e50a84e5196a28542728d371a7627fc68289990b2616342c28597126a0eec1df83c112b612ec25e8cb114061ad4186830b060a0d0c5028371240a481c8f3920d21e616cc9044d3b942a139465884ef09da251269bc5970b0a164c2c684e71a6d332e3d3879b1431285666584e71996285469d4d5981b61172665c539142a332c4ff4d3d8e7a1c2c38489dc990f100c9384a158a7224fe2728c87127e13d427c8a14927f1394643893f09e6251269dc5970b0a164c2c68d3789ea24d2665c4ef127d1d06384879b0e8116ce01e85b319962d0a69ac5b322f934be366832a903b044c1a582e5103a4c02659c0a7252522fe65988be9a4f349c1dd9273077a4b4a693c3bd1a4b0f8c1fc927a9a43095c68bc5b31469344e3cc89889a1b0eec1de8c7a988b0b9c19583290f023112685cce91405275e4eb8ce91409240e28d85230a3a240a681cce70f723b4c9d3891f1a03119c4fc43e584b20f9266ec62307760efc66e4ceb8d6a) (ReplayFast.packedGroup 6 0x14843a043bf86560ca43bc8416831714e428084be80f3062c03c43bd802e036c1cb81590dae0cb46a18abf0132040a1ddc7810ef20dccaac83628773134ca1643a186c60d7c302899687235574265911882ef13ac0bb430b8f121c9a159c6c90bb903a63cd8db907410326448907080f3085c10a872106cd014e0ac86d71f96368a00bc3bd002e0eec4634025882e112a00bc0171251008e3d886f8802f005c01185930b2e16142c68ec908d626ba011c053003f1ec409b878901a5005e00b820300a614049f34017803e005c0408023004a4e249c5825d12d900960118c73133a0e6c19f893308c6241a011c079004a267419a898f00a6008c11f844b03b64f82012c053004a1b3400f801701020eec1de8b87051a03242a486f90f6a2662064c30b1a1a014c37a83090a92173a03ac7830ec500964878079131e007c2c68255004a165c17c8017010201d41dd83bd01923e741f18f9a81930eec1de831b1f7a0f8c7dd407987720cd403c898e811b1ecc8f5407980a61b3404683b9067e0e2c1e083bf00f20ef44b782e7183e05140e981db1a5e25b411f80e90566332c23e845d01920e4223ec05312de074c17380230b2612421c8c30b13e227d44e4895881d3014c36683b9067e02344b694c707820efc03c80e908be2822074c0530d9a307c66582e71a5e08fc115896f03a605141e083bf00f20ef467480e903e20e2c1a4847d13fe270447f8a190c621c24064895f141e05cc1b887cf0ffa1ffc1c888e91112209435f86c116ea208496b40c98046164c064447d80a61b3460f8ccb12de05141c5830b1392014c1738d2f047e25bc0e980230b260a841af837912990ace029823b8d9a531a064c37905420d7a046c3b9067e0cd4029808d18e608ec06489cb12ee08fc1738d2e847708ec1dc8335131d08ee1dc8335067e0234029801712de0b9c697823f120e36a48a8408d80a611f4366823b183e023211dc0c300a6008c2c983bd077e031c06489bf12de0b9c25d408d80a611f4366823b011a014c3d880d38d5e1be2046c47d0186014c0118593077a0efc159808d122225bc17380d30977074c22e84918f064f42046c05308fa1b3404680d3298e2702069c0530d9a034ca6389f48477014c01189c5123e034c4b782e713f2074c11d8d2e856711f4029802309220acc4e1896f05ce034c0e98d2f13ee08ee11d878315160d9a248c0530d9a030c1cd830b077a0efc48a891112064dec0698369122e31a453242b388fa261c06982cf0c560f041df807900a60c2c4b782e703a634bc115808d13e214749c3937b11320da4411835f051e0aca23ec9b9018e034c489808d1395112e366832e87d31e642b143b993320dcc615805287670dec3b1439187220ee21d8c6bd066e1bb21cfc7810ec50a96056865c832728449a4938682d31e742f187c082bb1e2427140b1815a0ab2029c1690162337402940b1877a0f040c980b102ba0efc28c82a485630e043b141938162014c1dd83c10a06151463b40b180a614ec0588b1918f102c62c9858d0326014c2c285970f5a14ec15889351402178c058801f002e4f8c04040b180a61eb429d82b109224f8c1df8919016201d47ef42b1877a0f0427d957d0ad50a9622f846b13ed08ee1de83bf1ab1064e26380530d6a064c02983bb0782151428184ba8327064c029419f8f3e24da0c9c01f0776005c1de93e3123505de0a68d4082eb036402c407386825092029c05300e605762cb85850b261634764407380e6007c00b808107760e7a089c37928a103a62a9855113f502c62cb85850b260eec2c683bd078224d45018919140227ec03a85e318ea323a046c3bd077e52fa039c53929ae53ba02ac5390879014e49489b700a602c402a8073133202344d140cd86de4dfa046c30b0a461e640f6856311361fd41dd83bf078214bc26194550a2204a40b681c90eee12f40d040738616148c3cc81ed0ac6226c3fa83bb077e0f04a128343141a01e429789df2702130a02ac30b0a461e640f685631146214c44d88c51132221c1d8870902e64b5c02a812b025a01cc4cc838b06e250946ed89890e860d0c4808113011a03a4430407380e60da42918799061607b42b1889b118a1c243a1860b02e632cc4c440738736267402a85230e120c2c3cc81ed0ac6226444381730a1a05a4066839b133a01cc298891080e704ac18585230f3207b42b188991086227446e88a30a9e0ef41e0839102ea24943fd8145029a0574039847f10f620dc1718ddf02ee4cfc3bc877709c61aac4e64177877a0f0465b417581a6030c1de83bf0a62115c48b41698b2e16142c9858d1361044e18581ed0ac6228c2a783bd078224943fd814d1a16274a02ac5970b0a164c2c689b10f32148c0b9830b03da158c44d87f51d0a2674314870913320da402a80cd861607b42b188a30a9e261c1c880c7124a1fec0a6953680ab01542988c011239015618587990ac6227c2a783bd078214c448883910c5632e2029c0b107760f0402980cd1241014e05883bb0782014c066896280a707cc4db87990162157c2a7830b07760ef41df83c100a61fac3f6887d113a158c28d84c3028216ac644807928aa144423e895503a61e044ac94e509c6112c88c895a80a726dc05883bb077a0f040298ce900aa03342af830b12b60534a5180710a06343202ac34319aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300c4678107025d058e3c5877d0df203fc2ab855915d60f9c48581630f0a168c371869b0a42148c64e4163922a242c1f38aeb0f0a06ec07f85a30dc6300c098869b0cd219ac3f087390e6a041c0b184371259245648583e715d61e2c3be86f903761fc407f851b0aae07440ec8559014e06640db87850b461b8c5a48d3f1699242e57587718ee239fa1f3caeb01fe242c1f383ed1cfd242e57587858ee23c0a1f3c8d50fce233c083878b0efa1be40dd80ff0f1e155c2ae86e3026206640cd8163086e195c91b4163837603fc68782fb1a1204be70d831b02c5001613580ff1b2a36741f38dbf0f0a24a467d80050332300c09788d487cf1df42ab855b0f1612b437f8bdb1b5d09ae09980ff04d600ec0dd83e684d703fc099826b07cf330457583e71b4109ae3f883c30a361df42ab855b0f1609ac37c8503098909ae0dd80ff0b4a4c9442f87e90262066c18189390612396a099c133089e155c39f855b0a0604cc0dd80ff089e09ac485873f0aae156c2ac8cdf17b62bcc57c8daf1e9614748da8a7284d71cfc07f85570ab6505c258826b17b624ca39fc77d0f16543c37c41338efa1e2c09489150e7e04cc67186f8826704a448a873f15b607440ef802d01fe078c2ab855b03b2140c5ed8e691d06043c09984010fce3b3446a84a11e9619ac601473f8efa155c2ad878b127e1cfc76384ad0dfe2f6c78f491580e204a407f8475127e505c13589410a0e245435780ff0aae156c2818ad317b60fd477849158efa155c2ad878b0e7e3b0c25686ff17b624524a0d417045615641458a98927f146c3be85570ab61e2c37c8503097d06569618871032900c649f803b006232f249fcd5d005a335a3bac77505fe327a487c775026204444874933926636ba49dc9e3050524de5ed8e82926b0e7475449338972345c766492f9de205946af491983c6077c0e881d91231246e20383ed123633923acc5ff0eb2189a005d57100161ada494c6690cd624a46d5492d8ab615647368d191e591e166df80ff0a361e3c3c2877d0aae15642ae84370ebe195c6dd8a6d0e6a193405e88a4925704a401c821f101a22bc4958adb092a342455c8d289257146c2ab855b097e54e4691492995b6363a493c25f146924862008ee4923f178c2f38b08923b1694701491b95d63bc248ccce51ada058474149179a3238f248acf0d0a0e3c7a489c141181124463be81d12595243e0cd8ea49217168c2d38dbe920f2b6c72f49058a9e052c1158f390b191d6ea0a823f26560894113862d0f9e22422cac36d1d9d14660c0859507921d6a1ddc3bb14ca0cb43bb851891fb186c310859c8a7718743128860852b07c43d093768523525c472407f8522021a03bc66b0b521cdc2fa8699119e4b040838294802b14ec485825700ee124429d890b0592005412b801d0422084c03f8c5a8a7725a400e82110a751ebe29088fc85631ebc35a82b0920707ec05e854710ee06da480c0a30c0e0a8247fc0e3004d23f60b9935b225e47a247dc537244e519a0afc5b104ea057c60148f783f236ca474c111090122a60a5858c87d31c2428e88a911320fa2473c52909f615ac0e5946a91c7174ca94475b8a8e06042ca8419017e10f200bc0170eb5238600b8acc9123005ca2b41c5802e0712347c0170d1d1c6600b871882af005c0ab4889802e45120a4c017029121de00b941290c3005cab04845802e558a412c01727b9208e00b8d309043005c580481d802e2bea40dc01713d1205e00b8c0a900b005ca10469f802e1a7a09dc01702751ffe00b8d708ffb005ca6247fb802e21120dfc017037d1f3e00b93588edf005c5604743802e26023a0c01711ed1cf600b93388e5b005c9874729802e4ab2393c017255d1c1600b92a6804f005c013459d802e1672381cdcd01491bd639a85728ddb084410986ed04b91bc629588de8ddf5204376c257238d1ba628a8ae88d831e0c32f4331842e084c19846bf8db24fe22d5c1ed0b551aae0f68d12897b1e6c25e43c186e20f02074c0e9103519d606d8aec8b330dc461e45358e2a14d217ac59905e9132e3d984ca8c2313f430846738b4e34e2336c1f52aad18b60a88a168c571e9c63046298a5e5542307c09b06b5173e00b82a709224e322e2c03322b916ce19c93288b571e6439445978b3240820a3c20f028d165629788e68b2700d4505458d86863d8217ac6d105e9161e0f48c548b0b0cf46ff454f866a364a2a0c54b1b9a532a269c0db258903a624882c70596279a03cc079042e084435a831080f3355403c84d3132a26d44c8836d042612444b48dc7042244d203cc079130615044ea849109a627b410989f280f3085c10a835f02fe15042698491042601e4074854f0b0a27cc4ab458589a601e41b889948a9f271c1b8895081d325c41b8894880f312440748079045a25a2074c541131501e6109821121a6085c10a913106be05fc1b0870300f20d2426984911b8e26544b489a112960ccc29081eb187a03a46c280350b624cf49ab4549842e084c6974541842e084c10a836106be1e049f444d38a62134a29dc213002a336228cc1cb075901de03b896889a74d1c4d2846d1215133e2a0929c899714e42808566897b0db4a8244bb839a319a248c985082f2e241099453082d11f62c385950c4d105e00e821104260054040825d050e25d423189048783) (ReplayFast.packedGroup 6 0x2d9c16382d508be30123e3c3710f271e4c641846b18fd1e4e230845f194d1e3e2308b3c8c07180c212478b873a308a3c2c7190a2d1df62d48735117e1bd23bac5f3076e16a433492f72615002e065820b1c9a38dc7228e51001638ea3b9d1910016464a3b8c111033200cc0ca87e10269002e2d485f3076e141c33488a70afa2194458800a8eb350945f3473f8206373409387fc8e7b061c387c183004d1a3651c846308da2de2338c5790d1a17aa26cc4d928390eee1c883ef11e50d562b48567039653521a9c9eb2276303a171c4310471068e3f283f52ad5020e4358082828f051c2358461147621ac5bc4147970a28f422f886b16f504b617383730775024e38781ed09ee49dc44c8887119a0edc0b9850d11361fd4421889d10760e343cf81a319760d541a98671012204b4095814729e2249443d8093106e52c417146d9a6f217fc21f4683852e061c9fd92c880d701ac033813a8d0300cc0cc92ee8cf3079c5f985368cbb18dc962922729f516be35288e08b4b13dc3cf831925b61f922b8c0a10275157636686f88a9b1c2c1b7854c8ab7134c1ee4005800a238a2acc0051029155e0028b26899b001457844c9800a2dda262c00518a1124e0028a66889f0014341426d800a3c420f2c0050cf1078e002952e83bf0014ab741d9800a1a020dfc005037d047e002811e83a3001498a41bb800a4daa0c8c00511e9059e002873c822f001408b4163800a1e4a09dc00503c904be6a88dc11a8904360fd813a81ff489ca0f40d1800a084c3a3874f0c3a4dac2ce405d821a064409a40059d22001201ec3432191001ea1492f0800b00143b9800708661e3c3be865d000a1dcc003843510fd00eea8f8c92800f00f4761803b1a2a001c5758ebd0892078c2ab81d10aba040c71880f3064a29aa01dc03b0f1e1df432e8edf00ba1944718405d8aba001c5758ebd007a3b0c2248bce807b03440028773085a1e3c0f1877d0aae07442ae887280631abc5ed4007800e01743be85570ab61e2c09780050ee6129c02e8cd7006233cc2d8803d000a1dcc2ab855b0a06124c36c8ce10cd21a5c46b88111a6a09b4664405d8efa155c2ad878b01fe3784202805c81ff1014002877309520172018c0ff006233042028dae81ff00c466080050ee6129c07f84011b390346002842f0ee5017648d80fe807b078c0ef877d0aae156c0e881d90f1600f4002877309520172018c007006201763be85570ab61e2c6f081e303be1df42ab855b03a207643c586fb126d00c6003877d0f161be46cb805d000e1df43c586fb02c600c406889188063058c3c5877d000e1bec018805d03be1df40e8878b2596390c4728279065a2a5c17d893482c7058c003805d00621e2c3be86fb0aae156c3728b7f04f239520b1c78b0efa001c37d803100ba077c2ad81d10ab203440b18aef153e09e4133816725962d3c47284c9122e0cb20b3c03100ba1e2c3be80070df603440b18a9f04f2390a0b1c167123103460ef877d03a21e2c180830701a100c62ab855b02c6140c0038cf3000a1dcc2498ce10cd2129c66b85af095600c436c8ddc82c71e2c3be80070df633cc67286e500ba156c2ab8b7f03be07449658cc911ca09841968b3105be0bec0dd8cd109920e7462b412f8df6058a02ec007000a1dcc07f805d19be1b8c253812e80bb113c07f83f528220172227c0ff0ae2001c12b8cf30b4633242278ccd0cd6194c400444f889e332407f805d000e1e2c3be86f91222156c2ae82fb19a20e7462683cd18ad113e003878b0efa1be448881df04560cbc56f43e78cd60c6c70d92cd180504be4908cf2800f03fc002877307ce12a42598007025d0f9e0028773095210041fe8ce484d72f542ce41bb8ab615646668d1919c1001e1fe8006826716d43ac412f800a1dcc25484b31d9900ee00284390ee50016002873f0aae156c28180050e7e03fc2ab855b0375001600280ff089e00ec0b28133127e2b6c1358f4b025e39a2135c5570f161df409986f91ae904ce518844f000a00ec0b2891901fe2bac1f6892e8077113c07f851b0ab615640998e7b0b4a31042628a85282e042401d89271b2900ee18480ff026639ec48e885f0fd200ec2668e7482671df42ab855b0f160f9c0f181df0efa155c2ad81d103b21e2c01ec6ff126d0016002844f007a155c2ac86b502822a22002c03d282e03fc002825f0b4e37b4a79880f02121f9c6218775121d00f607f80050b4e146c099803d04ea09ac0948dd1098628d4483426b889e03fc002803d04ea04cc3c5877d0df2169c2ab8559146a3b943718141151e2bcc28f8af8807b04cc07f80050b4e39ec74d803d1c16217c40887c714f904ce0998aeb0ee209ac227813315d603fc00285a704ea19cc6e894f3101e203408887e7115e04c40cc878512561b8c21b869b0e6a24b2135c78b0efa1be407f85570ab612bc0ddcbdb123504ce3c5877d0df204cc2ab855b0a0606ea002c1330efa155c2ad878b04d6001466b81bb07cf12b46f041bb8efa155c2ad878b0dfe058e5ed8ce4800b058c07f877d0aae156c3c5800515d612b437f8bdb1be100160b19417045600140dd87f104d6146c3c781e30efa155c0e881d90aba39ec18483ad03723a846de8e310586066c592839d08be2cca0b1c00503761fc413580ff0a36058c73d84c31dca2b6c72f812f8cd6)) (q (ReplayFast.packedGroup 6 0x1cc116c623054901ce12b807318921edc5ca88aa80e72afc3778333045a2b54450807325aa09f4281825725aa4aac6ea93710cb60d3c48c859b293236a470b80bb008a267c5138fcb15d101ce163839b04ae01ca450cad5157e095c19991950a06131c48c90e31b9e463424a84af095a464c834919d0cd204444504073a9c62e6c0398b0c95ab2afc35f422d957e1bbc555822c95a7196c32f812308660d4a55fc25711561ec49cf8b949157095c455865a84fb48cc13e82711f8e4e1487c48ab87ca16e445544e789ce2afc5574acda76637545f893d686670cfc1998aa2845b2abc5f38ba90a9e08ac11692d5172d1bbe377810c95872c7c1b88bee95830dac5944abf89ce13bc5eb48a19bde228255ccab506da2a92555d4eb17d104fe09c813f004d2a7e3d0879b17dd2a0e55a83711501139e27384f51555096e12d90f321a609a4882425b950609d412d914e953b1394a6986be80a7014c50f4a9989ca13dca698b5e952f10bc3044a8b8a6e1eea544c5030dae242213bd0f9246609dc7e34a85806a00ea2c6cb5916c61634549434186822f1c19f8ab286830d0473e46bf8d7e4ed4a57492b96b22a4c19a8b548c6718cc31a892a8377032c0dd45e58bca2a9a541d14104be483a0abc1570a2529f60e980a50e510e8617383a094e71b342ac89b08e7f289c39f4a3d947a25ba535c7992699299e2048faa94bf04bc2cd4a5987c2351a51ec82315b128e636b81592a7e36d42ce4a359b0e303a270c41d04710fae1f58d2524de0fb493943eb87ee0fac643444f889e13842ce4053a1aa014a518c3f72605287e86a85028da71b4c2ee4a198c6e0d4a50bca17080e0fec90d4a179f860fe47e44a158df212b437f4a1180a6140a507d49917a1282e6d48a0a941b13dc7304a0ba9322092504c4b5088128162bf952c8543449c13f8f8e8143028415182a1030618e44444619848e1862501d1ab07da4682500d1ab07f2467a342c3f91a2e43b230fc6850621186630c861f0e5a094a1f1d18d07c6463a4ffc5c30b92171c1ee9138906b20d48d949fb880646e24fcc34f065927de87090e9106a43ba38fc0fb0e3d0a963d582a493eb0dec70b49f393260cb24f7c14b13de52c24f8c00f28c527b6700838693d3028473549e781420a8a38fc0f9022e1c121b3c3670e361c7a4f1c09d08b927861738386914b2294291851d168d277e36b880493bb041c43889dd0cd220d423f811120f1277685e8e4723f1276e09e8026906b38ac41a94f093b31c6c1b349cb8f02272a4c1c9830991275e989923293ab148c59a49d392123f2c21e49d1a7261be43668254829302cc0a449cf85f60efa4e6c6e3067a30b46198b2b0a9a30524e5c6091325272605a8726863f0c7c26149c78e423bb24e2cdc928fe445a4e1c2fb06ce061c0c1881a9383189430e899282b700640ad49bfa60a50b24ddc41d2589258e21b89631a8d1b063bb86c093731de4402455d8f6a15724dbced9153926d6035824c8eab33f46a3474d8e9a1d52129c99302c50006a46800104a5003e00c800e93671b3442d49b1838a1be24d7c639054e12441cc87b110c2058a4d2c4e5265d268ea0d94ac928b17ec38d859c801f003c4a249a198c61b4c2ce4975983a25d462f471f8e3e16723aac75502c5267681286e12051266e00283dc93330dec4cbc2370201264e36a86d10b391c6638c81570a2d2646a398898931f1ecc2b6498b854e12441ab8299038a0c524c4c9610201261e1a382be930b17fc2ce415b8042056a1acc3590142385a4c1c359027526063a5875302c525dea478e1692eb0cf456a463d8c7a1f3c35082a289b302b4aa7406d80da13624b6c1cf03c204124b2ce390a05253e25384408dcb253c4b292690dca49724b2c6e30dce49824b1c22719fa50b4a33806f260a1b5c40e863b1ca60ba440d4961886e10c4269893892bf4da49d7495da41e101c7e0495b8f6207144acc8610df1255e9af8955a58a24e24a9c3a9075625460e69406929f484c90786e1241525362ee872c92970d9438f826a8ec351343b04099813203024a4c5b919d91d8635487a90ec1251e14c826b80f2089c1354945803622224a0ca6308be297a0dcc1d5039a06e249fc7810eee1be249cd4671a8d24de0e6817a926b0194a338b3a84df09c41378fce82cf21840b341e58e9e0792417c82f168524ce0229402925f0804081492da5e651b2495c1c5288924a66a786fd0b6a2182493d0090dc6402a490c2ed004d246e08c80269233528445549178e6a1cec8d7491580be51ba488c72d0ebd243e09182c31de9243697980c091c74d04192c32511c5242e0ab851491eb11ac47a4907803628a23e5c0330fce1f6c71142d194b213b4168421b8066066404887cb0435217e976945915f917862f08afd188e118432acc4d066a30a22f0c85f0bc2195448645e18bc20d0c2308ac291eb117c61347e18fc2051a479d1a7202e47648eb8cf923990c9619284631799238ea7f8a4e86ab13ec1aa48cd8b6237b245fc0b50e091bd677493070de914162bd85ed0902141421247d781e600d43eb887a914f132c536487f8e4e137243dc0351a2121ce382848b2991217e19e833715c11bee3c6877f0df51dce8c791332336082c2e8919d0ee6465a41bca6f144a11bc32a92ed15ad20566ab8ade8fe3043404347e18506) (q (ReplayFast.packedGroup 6 0x17c06c948d04a20f941a38b550b1a052c5494347a7c60ca419789e10ef247aa01ec08700d222ac01e87cd1dde048ca7493b1068e4db42ec88e129190d1ea4c89770a0500f604380e7115600f4472901121c61b5c056837b0e961d4c0c883e5068e1fc62c991548daf438c01a948d23324db42d383e50b261f148aa880f19da21742db9325231900f604388ab072e1fc4312861d11c20b8c4c986d707ca248c4b8897b12fe25e401e897c8fe3021c03488ab0f7a1fc41c3948f143d1fc6455847d0fe1230680a906d21ce00cc01d46df837a032430bc91f163916be89b825f21cd01a604380690b5e239421984532696470446083e51536275a2d7c069269601a4043843308a623ec51385b701ce22ac46083e506520cbc10b89930bfe1f343314069a3a601a2160d4e900c6539c06c82c083cf36a447c4069810e01a4472894303ce0f942448a9a83cf4aaca73936d01b2176466d8a2708f101a603488fd21b101a6043806907ca38e42448b7e80d3021c1098063010a010424489a500d2185c2ed85370b5e0c5a034c9a517b6519c0f380690dbe134a4a1d19503824c7a49ed193202246448cb877120d124664c985e491fb07041f548fba382269247bc9c111c302b44c0450b8a162faa455c053010d22a60e581b4914b157c45246718b4619c2068c62501a10a561a18294802f105c00b4891882e2382171c77905c5136602984d880bb00cc02e481d8b5a25ca1d8c7a107611fee3d087fa8e835384448471b8dae2072227c4170e81098e2278262845b1c6c116484183da4a62341c0dd0d05184641288fc82a7054c308482580a600520ddc22b0375154e2a994468b4b16945e847fb89e230d201ec4f100791f7ea9f87fa8e072b0c5e346ed85ee0d8a1a0c34120b11b662c886d88d6710fc212852f088906369f59215031a074233ec32d2a7e1ca2322c9f304260ca2318c0270ffa1c0a2f4d18d1b9e438a2f2d53f1049057e334815e8b4b250c27c84f31279166e322897489c31acc907447989ca5332090c1210275113e065826704c2331a131c0cb1c4a098c66743719a22503498542f5a9324854042850303a217549a7818c858f3d4c86b429197b62f443c6844e84fb09f45b6837106d62dba13ecb0b160a2c1a11ccc8106c908be176835e845b0bbc1b04193855223da050c72709bd024e03e87050e4e047c2714053845a525c029809318924b5462c822f014208fc5fc40a181264b5431c865b1312024c62c9497189208bc56f80530cfa2a7432d86dd25aa090c06c8b892942005c120863926e24e1403e80a10326179416384e10396222409e87de845f55b40494145955e2f9c1a18bc28127024c109865b028a08bc12388fd047245446da42398cb6024c1098145045e091c47e824500fa0bd405a8a271b6908be48c8a9d292e014c5ac8a9316ca2d8c47d8343133e2d7a0a2c65b01260514117828d12c60402117c093028a246467e821300f60a04745954703272a746ea949715be04342f241458cb6539c60689888127196c1a78145050a0a2c6aa829100e2355448c949715be21043bd87b701262a9c5e18ba1178e2f2422f85a5177a0fe408682390cea4eaca5484292431024e1c589191aaa21043db8795292e2b7c0148a9d00e2182c13e81f10126064c5cb8be7179a2fa45d4863102961af40b58f3f08f24c720c9d49715be2a7408685e8812701c4360949701b63754270822f27864eaca0f83cb1b9a27b41b2809317ce2ea42ac88a8812707c40c988ab17762c845f182e106d6147c049427da92e2abc376859b03f609f2420d49715be197c0918841114349f48cc41459232525c029896916b22a4c5b18a9f068605140919547021a19f20a2c8a1292e014c5ac834303e20d3c1d39199109e1fb40a2832f16aa052c203816a828b05144d3915085d70bac3b7491980a624624cfd49700a62d6422f942516b64f0c58149198f62197c3198d5512d118663d5822b0196084c30c49059342058a035c22b0196018c640806a91f7535c10187b7159a2b4a455cbf5178d22860298a9890472fbc1b68bb88e0f2ae455345ab86de16aa0c9d4a9284a064c58846ed954e2ad4a128a808bcb166c2f285e988be2ef45e99425162917965e18be717521564482459b9552117c557455995562f0a127c24f140a0932171c2130f02264c0c842c7a8ce09f69d9822f85c6196a039c06b04a1014e02982c7024628d2029c22f29a6535c039827d058e21043bd8052845f0b1c31c82571d2e18d411742c7858e196c08084371a8e095c16385590202196c21888fa8ab30b1c12b891904b90b1e12b834f058e156401f93eb1b5201942ee455984ae01cc13e9547069e0b1ca4c8589144e22ac6d485db008a37541f589d30e0e1092198d1ab202643948ab808f15090b1e12b865b0d82551c0399499058e08bc9e98da926e21b7401f82a31b9a4cea117c25704fa2a74376865b23a601cc8758503045e0bac47e42c784ae5264376834f0cb601cc505803f144e0cbc9e993710dba0a8c1ab89f8854b2a0c5534291865e208c513427d84fa1ec432f863500e61b341cb865b0ab2454419889b084fb1ec432f863500e61b341cb865b0ab2095c8e389b080e72afc039827d0246551c9f68257154e2e845e38bc30bca17a42d2427d84ae2afc1488073292e2f1c2f4919880e7) (ReplayFast.packedGroup 6 0xd8c7e343ad875a10241ff90fd2696486a1d6cf891f924d2c1fe8fc286c708c45b180531dc248ca1a3c6c70c210cc606c94fa85eb1a7c22a41e786c20d8c14b870e835316441a3418d83321f2a0a3ccf71299020e2338bbc807b074c4544007810e014c041803d072606340034083807a001c9f580651c660fb4724403d81064d2c0a38007010e03ec01e92f50351051e003808701f600f4041829127d6019402980e7007e36a41f281e7095a51140a342918f6610d42b641e7800e4fac0328061219e001c9f5806509ce2efa0d4c087000e014c0c6c2f527d5020e01e8007010e03ec97a87ba807b001c01e8083031a10d4a60418d831a4d2c0038437010e014c01f8da903521afc2c6418d800e021c07d93eb086a01840329499092a24243bc8781075a4c641b9842b0a2206320d4c007086e021c07d93eb00c2019407c803f2932471c2158bbf08f20f1c3bc87810f120ebc14883ad13061822041c03d0106001c9a39499010e530407d93eb03a206a4198408383ce021c029800727d6019401f8da9242a5264091808311121bcc1f58503118e38e43b48ca086631bc41b9818c83cf001c19893ea807b021c029800701f64fac032803f05ea1f343dd843508561f842b6877903ce00f23f0c4ad000e10d421b93eb00c2019401f8da91512125447287728f9b021c029800727d60bd4032803f1b521eec21a934b08a62efc1f28a9a8f77021c00393eb00ca014c17a89ea8ecb014c3b28eee834f06ac0d3813a8f1f1e244e547699e460ce45d646f39db22ac2090c0b50fbd047608e81208c6b184431a85dc8dbf1ecc5a046d98f521be233cc7890ef62852331c52b14ed094e12990d8899f036c49744a982464ec477744459f2a2b8c22f8af687c71a7c43542f58246003c77742599b3218bc31f84d284a70fdc4fd40258f6a0092074c7a912b102163d4876280770e5c129401da07e065c8604007803a03a49a0800723820114042808700c252ec76987791211001e0748b8326820e4c00e803b1156021ca5d8ed30a620ebc100877906e60bd4021800707c6539c12c89b716c62d8479192a487c70704267400781d2021c76987790726080400e8b8329764d04298837305ea010c01d83af29320a7402080e7000e12a422240e9803a22ac074808707c6198c02284ad1b5251141568eee8cc700ec07483e30382021c4558663118d0f8e1f1934b07c601146d480e9238200742569445242a471c04387fd11560f940738cdb028d17a69b7935f0ed10f8e0438a2707c603a44f5833312de1eec545944b28cd0f8e2f48043010a01941f14663944e048c7778333276210fc4b7935e8b831b343ef4333866624aa074c34101d113262c485810db103a6264801d010e039c455921501d2070451388c7008a02143fe8cdb12121e24007886b0fc1132690a91c7010e007451384c9238201143fe8cdb151200f2264c087144e007401d92d111ca36d4222843f13d6019454587bb010a092c33c804326f212a42e0401d9986007436f8045238200ec4558087238e485434284c925221f344eb44c9810e1b7c022808501ae1bca00eccc30f1e007436f808723aa46541c980e70a620ebc1008a2706e613249a58f930cc500769a086df008a4704a4e801d010e28ac507478f807622ac3c7919523aa475c32687cd96e62b7453c478f810e1e3c10886df008a47044558a27242a1ff466d8a0f17b61e2426e808309420b8c91b478f8dbe47045df80870dbe01148e392151b521ff41f28cdb15351bce0438cdb0d7d1b7e47e86df2682021ca5d86bf21b11b7e47e8cc3068246541fb918c86670ccc5d08339154d1b5e18b89e106291b0e1f691c48d0b1ff449745af8f121e0c344869e8b1b1bcc9488b60899f2844222433180ca27aa003cc1b000e40548ac808f1181094659f878f169506463d986c2800f373c7ff90ef21b6412c01b800729f103a620b80e8807700ec4558087238e52646bb8a270322048ca5d8eef055a0944364885b29190646a4c91c7010e00ec2c686a913661ea442d893f0d92064426783310b6e18744ac458d810e00ec5138d7701ce52648e391d31156523412883e5099e0cc42db91c109b2132c0a344cf8bfe51d40e2944505590cc60438a270076471ca4c8d7704a2474c1f280e70d0a0cc2128c06326da0944539896f0ef6385c9d84331a02a439c8ac83310b250d1e2c18626866316bc8dc403b915600ec043949323a60ebca4693d307ca3b4c3bd93410402039c1c98dcd144e350c727814685c74924a1991990dc24672160c69f08b501a63e782c28077474c01d403d91ca228201dc08701ce22ac01e803b19b64f8c02f80d501b25234034947504a23bbc472915507ca40442c990e280d3039ca468cdb00be035406c84cf28ea09447778331188a0f9413e403b807a021c07388ab00d223941a3803b0f9a3bbca74806326da162c0688311062e04649c780410e8500ee30e80ad01ce4044871803b055a3ca41f287f08077404487180351c4a187431280ad00f2039c03182c126da0b8c8cc858b0aae1b7c01d80d10082022c18889211c2d0d1e47288ab291a4db43e686d7202101a6034858d12ca00f464a839700c603441a3458d80d22594455948d007a021c03193d30dba189c2da8347a6ca0c5a01ec08700d21394455807106d200f466d93e3144e)))) (q (q (ReplayFast.packedGroup 6 0xd9ea4685b708fa33b41b34a3f8e0613e415243f387e60fc45334a3ba4462f12509c653142528ae5158b12946f014c22249178e72245c8f2470fa3ba1cdc8ef41d983b21c3c0b14a35a58e2f22149c0531d45016e154805b0525171e2e385d122a525a62d485a123c5051e3af9373028d0f96109821107ca25a2254c053095128ae6968b1c8def10c437b92c49443084c037802694233c640d6869e941f2ef458a836b17651a3e17f83668c5f2f942f18be689c71c8c271458f8c5e09642c7868e941726246764a099d5e33bc746431f863e0c4a502c329065a17649cd45e79d023b842f349fba472422c0cc902887e73ed41f991c293f3118461249d7a956275a4f9cb650a462d7a4f2c1db024e22aa4f1cbc11792143c58949d593aa2ce20fbc1f71529278601084870141016609180591de9276e0918ef50732058a4b3c015004e259c06049cda396477c28391d08107020c5e149c1973a2c345c785ab172d26ae5638ace92c70fc48d040f581ea258a011c8610045259e43b81268c7b085431e465593821952412c4fb12cd1d6e3d68bfc80d3105c0344519904a1462369c4170eb518fe05b93c08c0318fc36941df8f66077a15dc6010575246e10b891a930b08544c2494b802a014c4d548018dce27322a8c5a310010fa62a883e88c7b18f475b41a38f3e068a4a3c9471295154e1c7855293b30bbc0f349d797d22f742908b1a93a70bd422b82f11155272e9138a6c8b9b17345a68b510a3a2d224e0c34313c918561d58615075126ee1d583a90ef653424cec993133926de03a954e9363267c0ce819b1fe1269e161898703aa4d9a4d2d48d0352005a4d0ceb503b652122e6c5cd0a46147c651499fa0fa48340cc901e81eb03d40798f74933b1eec19649898bfe2da49f9497f82460afc77a41f783e607da15dc2bb29f525f611f8e3892f7173c3e792c88e471de4391497993262082341c2f90d0609524bbd2c507b912ee22a84bb08ad25d696284570c7e0f7a4b9d01320d6468c8d48771234925c634f92c492d749a41f692508f5f11d43d7496792ce126c1aa496789b613743bc929692cb169c0cc94f492c73ecc077901892a3519c91388f88dc346ac37091ae929b159c4a885689287113c15e81d513b124be009916e925722ac22d4923804e22ac4dd45d38ba618ba490c8ab0d1e115a48fc7ad2751230667e936f118123fea9080e101ca0f6a460c8c128ce15fc7e948fd8b9e0af22e6c5cd195123ee10a82430572059a47cd42d25d633f2460d36f28ce113c75f82bc8d9f173c96443f787ee1b3a276c4f909da2a1a455c0df11fd01d63bd8074873f1de41cf46d387a21b4a1fbc40507ee100c7eb47cb832e41021afc7790f950b1603c822d06be1f3c16247cb8f021e2448247238f021e243c689048c672f4c5de836d176515c607691888a5703cc07a8f7089ff2adc5c8409f813e15c2175c0131d65077e36593268077077c01d8053002a18ccaa3403b8516196c50b81df00a6005431088ab11ca1f2c175803a879f0f6c1e79326856b4b741ec84ff11c900ee47283970f6e014c00a86230c361f2c01d899303b20b9c391832f0a560ad2455d34103bf007c0ef48a9a58a0bd407183de91432a0419a8b0e8f4b1e945114889a73a490c39c923a8fe31fc4557470f86ba1c3a3f8cbc3066a2ea23d2d545148d1bce8d791ad0e6a46a230fc61f0759077e3f880530516077c2818e390de61e9240fc09713c512765578ab31502127455647f185160b1c3d2c0530f491f6651b8a3b0fb228fa3b4ca2508da166a379c2570ed21bca3f0c32b0652264c0ed85fd14f91f2e029801511ca186c36347bb83b629f2378ca4714a60d0c51146df8626047440d44978932125c18b41f783ee07b451045cd8a4232721fec7b727310eb61889523062d0d8e31c874084ef173413b86df07fa0d8c9a087b306660eb437884331db5173613b934106c60eb49a58a5f16c62d842f187ca86c70ff4029801506c61732380c04d2285173613b934100a60d041188fa50246551a1fec3fd0b9a09dc3d986590e024d2c52f87ba87fb1c049a58a5f16c609dc9a08341152613e41fe47cb96c60d0454984f924651c0632d83ad84ee4d041d687b30dbe0ccc74786f0875b09dc9a083410e020eb454984f916c50eb613b934106820eb22f3c5e717d51eee5b0881f08de28ca387c6050e450f66a3383d886c7186c49442a18c6e014c729943884ef330c3dd827706823f1c5ff836284ef077c38787bb03be09dc150934b0e021f842f38fe504620ebc3e547e195620d145f541df8f7622243d885cd26a6077c3f887e106651fc602987f091131eec02987e106821fc61188fc68fc31eec0298647170630049d383730f9a08c47e38fb104f63f923e6c96716be25ac5818b6516ae4ff442047cb8a6e31ea3ddccc30d7d1e965af846d14651c3e5978b5e8de72abc2368a228de308c47098fa487ff264c19743d99c720f646b385d7065d0a8659683ff05423e7a367c6cf1fca0fe47ea46cf880e0fec93943ff84d2099c7f242a184fe099c8a9427784ee0a8413a83fe8d93282421f46c793260caa34dc373075e53da1d6c3ad14bd0b160ea82c48d2b047417c43ad84320eb22bac69b0aea1a52304c52f0d9d16360f887a488f3050c4ed4409933a40b21ffc2731fc90d1e364834687fb) (ReplayFast.packedGroup 6 0x6741b193f3197e4624029864704ae47b4108802b1f7e0a04363863980462b7a015d1ed005603b405587d510520b741ce91f12a26222a1b1c64704ae0a9c1b1918905023efc01580ed0cf60b6a0cec5b919da067444583850eba0d1c0cc91fc833b16e4676854523e216e467691ed0b1e17fc053821123fa0e7c0ce834725460e0c4bc885b15bd185e05385b928ea385c30b8ced2a822a441bd8347039207548f8819d23fa10b429f81031395185e70b947523da163c11285ff0b720844029918902f60a04121823f04823efc2ce894512b603b44ec83731449163e2ff85b922861c04008831328ea385c1ad89e906e62a4431389af0681163615491608b1310047df4555923a41ea268c43720390ffe03284fd04b20202159c28b00f6010c108857f0b120acc2478e3912320ffc4c98021144e163c09185dc856716242bf828b00860844a5d9445056627e4225891907b2394c513448f80a6217ca4993410a620dcc5c18beb10022ac2039c765293d0006091807316a6384c26892c9000207340ed8007091e0ea452f92cb0ef23d72247c0731c26182c2478b5717064d042aa834689a3001c4a480731c262d4c09184d1130e097424744d1835252344c285b7129201cc7098b5302460adc52f848f12ad01ce0918007020210c421b807328ee03644aa82ac80e7001c080937512da3204a4684a900e609742684073824612a49d8820100e515565b28b5f0f3227cc0f687f9014e03cc5198053099e3282247ccbf091d134609184310872134ca608ca0891f2d841b9934708d62d7a238c47116bd11a626f8bda889f02446f4940d28090f2e67f89e9036d0eb61428006874f24fc3af438b806a32646fa438184ae001c52f40c981920d1a1aec3ad06220bb41ae8742858b0a3413b42bd837a00741a3417b82f6261c2dc83cb082e1f3c35187830ef654742dc817b130e0f2c20b87cf0d46048c49880e105f60b1415e80dd07160e04027859687030c1c2dc841705f61d741c087cf0d460e9c2dc84170bf21b1ca22828b11c90e9e8cb9069202246348bf88d323390e2e35182fb0086165a162c17b130e17e4151801122864bcc145417b8b7205ec021804f058a0bec1bd803b1292250a162c17b009e013402185b9082e00ec1c582c5062633b435187cf134d0e2e0bd8225009e010c01d89531c26038402685b9071603240de8c4506060bbc2278ced06ba0214472861723310e2e1c582ef089e1514676438b858a0c4c3ab8cec82f716e420b817b0ef61e0c3e783cb0d46123a0bdc741228624bc14540e18b72105c9ba804901c20e9c11b85ff01361c5c1bd8139016221b421c863d02f504e6120824313b21672070c04926ea16e420b83cb1b3e0384029886d087205ec120824310ee009c308813905e21a8411b92c903b61234093417b930e1d041618379126d03862dc83cb1b3e01249ba84170c4e520ca4689a5035233b421b85fd0dba489c21c80c303aa07342e780e1089e21b43c2817b13860a0411f8b8306d211a46078265871609945f68a5115622f3c5db8bab17be1e6c0fa814b0aaa0cd40bc8a2e84cb0e2c16c8a231492290c52687a5148a052c0f8855502f20992234cbbd178a11a452343cb8c72553a1d3cc5d086e10e49ba85b9082e0e9c09187cf0d4601d41c2886d1ce20a0460743a78092367c96486cf10da07341c2817a872308aca29434795020b361668abf16350cfe003827685a71be41a38656859b0b3458f850115990b3619f8a2d05a62c341c882cd158d0e465678b171b222b1a19fcacf162e2b0c0298b1d03222c7c2f1879d08c22c5443583cb07220d0ca1d8b1285a70b4c2c6934116260e64561833f0686228458f823f0d9a1ecc697816313420b9c30282a325e61be41818288867f2b3c58b84ef0b1a28b49a08b13029a2b0ca3487eb0fda21f4427866d163a23fc09b9479163e4cb458a42d38b1a28b49a08b1303e22b3c58b814d16060b4c19f84ef28d21fac3f6887d109e118c1d38b150ed61344a3c458da6822c4c0f88acf162e014c58e86c516060cfc16a858d109e1fb40a684ef1f311b169a08b1303e22b3c58b814d15860ab411f822b161e228427786c5297a20f444187ef1dfe05ac58a807127b12b4e2178c06959f13ec566cacd07fa2c72566c46f091228b2561c77b157e2b0c58d8b150c6e2c7423790d514592b0e231846115852b1e9a08b12957f51f42368abe95872c7455fc05314592ae603d8006956f001c0804aab800e0412554c393072e239247ac8f5059e550a4fcc053178a23d60298a1a888b014c2228283066a23d40298445066a27e4a5b476d88be1db254ec387062120ce9ef897490633d1455745d18d6a14d202dc5d100b51a4e03e87fd0e0a177e04d8cda899b081c266457d8b5220c44198107263615f4467860d0bbe1a4a54dc08704ed239e294848311ce15ac3c0945c9533152c0de4a19824628622c2c58528ca3c0254ac4f92965171e2e3910924f52a2e2778b4493cb07544f242d385a62c0a544c2310bce3ed2543c169175d2a1626b85029507152c3b34a7d81b20ab42cb80688e5f1de439747a38f3e1e8a4fbc46b176900764fb8ff7003927de84c902f0332496a3d1c7a317d520d64fb8d17230220d48de4a7997864cdc5f24995932a0b3c4a54a77886e10d43b34a73886e383a533c09b283d)) (q (ReplayFast.packedGroup 6 0xc341df801514da02741a585b908750efe1af814104c612bc01d82a112710d7e0a080471219098e0a08ac5008e0204131432ba7220caa131c26307ed0d4632d8a6c869716bc7294263828250e49a592f3051610dc0a0830d2872027425186fd12a2196c6d2826314da15bc77a82e314dd098e0a085bf086a4d2c18383012872025c56282eb008e026446c8015006250bc6cf897b0c2a19bca9d84cc83bb1bcc48b870e82ab055419441a58e761ce48f24077aa2a2b7a018c34b0a72029c1af8031060e098a018c34b06a200c40ee878d07320e4c03b849f0956003426f86fb09d101de1a580a706be0694a8b83bf1c4238a46f98077087239321dfc0311ca10d2e053835f0696098e3f982631a2e27f21a5c3bf2a2e029c1af81a50062032c3c383950efe0e64183876307be389474c8e731bf2395c39c82a906962fea1efd51701960e541cb83df1ca238846f98e2906360d2c39c8c1887bf545c065839707260f7c18d8dc3055238746fd87390f150f7e72c8cef1bed0efea8b8e111c8a0c1c7438cef1d55098e12b800704c50d7e018835f095e1bea1afc1dd039e12bc3bf8613001a1e34251846886a31e443bf865e806312c400681dd0efe073c3c684a5096e137c2b5803086432224909920d0e6a484215dca290567018c1d6427381b22aaa132c7b7273d06d667f89e70369082e47f94788367115415d8456835f0a2413b41ab8c9a43f20adc9d5166d027e0ad809e833b0fac72783f682bf014c192412186be136a045c15f21ba08440458fa3008645d40d5828100f6456c8b1819d024210dc31886530c5a06cc4fc412182be43740458fa3008606742df81ab22b6458c03d828122ea08448bb864f036627e43c78121035d06cea5d8531139e123a0d7c7bb0f1e0cba0d5c08b000e3e8a0afd17502be418c8b18673101a22bc40787e7007206ac8b581af22f21b8c601866922e212548b986fd02ca2aca0d7c4ad094245ccaa4917082bf458c0d5916b22ea12e4251917902be45c20d5c3f922e906768ba83f922d502560cb83468117101c8ba405b8b6200bc139821e8057480404a808b23e600ac02d9201080e3efc14291c083272c8c19540c3802a0104497892a80b7480401590f1231209c406191f31a6a203c42e805b01ce064c702855483274804061858923e5030e061920300b6462407984d08187480404a8193033a47dc01590f1231248041388de71172030c461419d80b64624079842b2039064e04591f280b7480402d809587da47d202dc05b1f7e48048c480952406193c031802b21e209c42d385db07be4c149aa8cfc81874b0c40894670f8a111c95d4095805643c48c4920104e2169c04591f3086e407421487d723ed022e1fc920080b7101c900402b81163efc015934b00b5022e003802b8116462404a901d0056480c900864f2a5600ac901864f0b42048c12b8095203a47b40738ab10186222c01981611f7e0a0489f82ad03264584480837123ed030e0d591ec812b00ac90191ed012a014c061819d050246249008fbf0c9e2ac40b0888b035747c4298839d1789067604a8053077d030e04a80530056480c8f6819d0186222c89f809500a600ac90191ed1cde462409182ad035605840b28fbf23f603e407d92010c9e0acc5cc83ed055247d48b086db130506ae1498aa10d361632061c09500a600ac90191ed23e24624298839d178a193c90040958056480c8f6808b080206bc83d8095050246249008fbf0c9e05845584095811602540d7831306fe06cc06181aa83673bd48c441aba312048c15f40c3835e41ec8f6820b1f7e058404a831303560dfc1c2837903660da4200822701160124a7b809b079618f422691891b62514c3a080c328c20994553420ba27e082c04a81af062606cc8fe81ab06fe0e141bc80491e260da42008257011600ac90191ed1cde07448c4920102463bd42d0864f0b9251ec73886d3057e26b45f68bc5176e2eac0ed8967051e0f2c395835106420cdc23a85ed108e19dc23b41af812a022c0159203060e06bc8f891fd0ece1cec5c18bed14aa2f2416c9188812b0254200c08b077f47b40159203033b48048c4827b1b89025601592030116236417580951f7e4624076c6512a9902568b080490502462447e9201227e193c1548b9880b7016c8f9408b8056196a02dc401240100ae015901d26ea095c024808b1f7e0a048c480e1240244fca3b91610552016c029857080b710c48fb85f7012a016ca0191f4811700ac80e83fb086e47ca015d189077e0674045802b22c2182c8f684ff23e20e742c780ed1f7e0a0489f817b05523bd49a38c2b078a4e9c5c186bf1381163e52383c5274e2e0c70344ff81160efc0ce802b22c247b444584ff0502480489f817b055215c63298b98877f0674045802b22c216e48f684d923124ec48b28281240244fc1548b991542178c5cd8d2f297623d45c8419da3da474c3808fbf20f6058454982792311022e01580a70b720844045819d0086474c14087e0833b46241df805323da3efc0768a47073a47c40ce888a877f022c02991ed231230041df888b184213fe0ce8fbe8117022c3dc918906c7048c32f419d81da544a045c08b0b72084430d80228117014c015916123da239451285711f7e0a048c4913f055205ec27f9506805716e48f685ff0b1e089430b808b0042) (q (ReplayFast.packedGroup 6 0x8dc9af84b7244e12bc24a80d0802318942ff82150f021e0c38b874b0e5a0a7c9af8e17244e004400c84fb07b61774121824b2286187a068c2150f12048c3e780d12a02239449e40418e3a0102068ce65051501a638b837b081e1d8a020cced0b6e0fda00bc01700d217fc198870c802f0104676801713ea02b405180b189a608f200bc0b1000e01046768069016201ec00b87490ea210cc06880ad0ce90346a84899b07d5005e05880d1008233b403e807b136e0e7c11e85ff0662085437b84d312463734480801726bd0106058800700d2034405886250afe16dc2dc85ff008227a408a8331026602d4051807b050a040c0fd8387052e0954a478975047904ce2dc82151c2e1c141ab813d062904562ff83312a120854100813b000e01f4138811f022a1302020c069016203442bf85830b6e16e402085b90759010603183170622010408c891b1b5202d4051843d0d06127c11e941511f206ca058c13308ee17fc0348277066204140e481bb19da02c4121898517aa265a0ddc133133233b2099c0690b6e16e431281bb14e901a609980690406123c06c839901a2085467685b728324cd455586930aca047c08b84c282674f8c034c1330202123c06c80690246258416141bb851a0002099c1bb1292123c09982b9075904ce24780d9058606ec4a4813301a233b40d485b703ce51e404281d883cf0e6406c82f7000e08fc0f342f7842a026c17b41e780f601f49d281e706ba12941c341e7842a12dc21e829710e654c20ecc1bb091e001c06c894900f601f41cc80d1042a23fc49a9227277e248c0518431274a054c3de816303b20d6c18841bb891e036406885ff042a079c2db8429086e03a40dd9227144e24d448441e780d2123c06885ff042a0d4c00380d902460b0ca49823f048601ec03e8399042a155c4c086d915be231c49a87e3244e512c26180a30e2e246c0f343538c4a06ea042c4d511fd01a62588625091e12c4068806901c208541cc80d9013610dc17b9151087210c4913808506a60ab2042c2150bfe06ec11b8717091e0e6406882b928ce26040428503092e138a17bc00701f61c1438f8439023e130a034c48f00d20a5ca25823c80d3123c25880d10c4a2adc10a81010e0a385c03d807d144e373406c83990bfe06ec00b893512be23ec03482f714f9005e38b83990c8600944c086ed002d12c62478ced0b6e12c406c84cd087210b40809227126a27aa266d1db07f246da258cced0b6e146c25884b7846e46fa258cced0b6e52344a4848f01a2085414b8349181e27ac003870511fe1f8c12b84c705da20d2247d477091e33b448085b7087a123c9f9894901a212962558856891f4fcc1bd848f0c4a17fc068854527e6240410a898900ea4f8c177859d094a176c6ac823c894b140c300823c891f4fcc2a280d10e2e0dec0424477a8ee04020f2c9b1133e409c0cb908883771c8c430850282673164a3b81fb0bfe53ec08140d18b6a33b42da85ff042a0344351859c81a316d42c5874f0e8e06ec03480d10266282c18183ac81a316d467686a927c613643a787472a1216d42ff821503ca2414068850308e70a2c13b406981b201a2234d4c1094e15ba226c5b70852100634f84d287bf217c235859a87bb18943968904877f4edc8a342ab9392289a138c8bf0d09097e26f84dd0bae0f7211ec25f270608f212fc0530ed908f60298be481df03bc7da41b9880a100c7e44109a12203c61fc909c815f151c0dc407f80fe0a2a012d4530bb651e2004c3bf2196002420190c28013125401290b700123ff421a90c7217e141c2008f83008a432c1f690b100ca02bc28981570a2207541558783255102be86580091ffa10dc866864d07be2f7a012c00908563ff2004c4011f06009482d80452196002412b825f1b52417a004c4011f06002485b90cb004a416c2d387d720e9002621490cd0012109c8634009a19610047c1802520b609c4865864d08023e0c012905b006a011477483ed140e201c407880b216217d42f885ef102621c43ed886f2636019483385730806085405187332186009c084857b0aee125485f850508fe120422384c70a4214742848473285a02bc07580f120be00242a9823c8877095c00343bf877e429a1efc3df1f06100620390ca87bf0f7c20083bf1ffa429c83a90cb004a416c2d3865b0fae10a485b4401877e08cc85343dfa1960094138905a877f0fe4865427184e241d2012c0070502417c84783bf07be10ec012840117890096615802517560c6c445443ba0ea194c865440187be0a0482f908f077e41d41ce90a10246222c17d831b1a5e2eac16c82cf14860ab45c643df85020efc83a90cb0ca6423c5588beb09f20cf41a190c317562f1471c8f32877f432c0298c2100fe01941f690b0869706f406442fd83aa07340db42a1837a0d1a04ec74515bd011e0a084af2872011c1508ac5064a13ec1df4097941e11843e84047802a12642588141287212bc255809d0876011c17e8097158a0f7c53642fd8c4a025c37b82fd06950f7e27d8975077f4bcc1ef4047828212bc2559439013a10ec04b8ac5291a011c27d897507ba4bcc6a34047828250e497984af008e0bac562801514da30bc491435f914a2dc2131c1412872098c257835f077e2b1427d8097013a25d41efc3db1a8d0efe0a0943904c6126425584af0602) (ReplayFast.packedGroup 6 0xa720a3c88d0a4d023e04780910115045619187970491025e23a927480d3052470f400d8d6a0032020c12325923bd2006c4cb0f5a14fc2b681c90ace08341f283c727c600542a19409001a01a425780411af624cc6108495158a24c477a814708520fd2020c00d0a7e1eb42b681c900d24d2c0e6820d07ca0f1c9f1801528121c9402087670ebe244417d87130906170c1da8ef50516176c1f340418f5a502429f820d0ace00349a583e5085213ec02084bb285a0a2a020c7ad0ada0724034854315be025c4ae81150e96078a010d0f521ee141c87d400d801a1eb429f856d039a0834a0493e30042048c77a8e1325920b0c1208d7b002100869f194090a7e0f943d68567001a10a421b852d00420c54020893d11ca287414640218f5a14fc2578566801b1eb429f856d039a08341f283c727c600542a194090ece1d7c488837b0e26120c1da8ef5001a2b146bd8287051a0932006d3e32812083429f87ad078e0054488856d039a1d9c3af837b0e26120c1da8ef50e2233dc29a83e50e4a110456f800d0c060b044998cfd050d00362e18019004235ec17f82870bb60032143c2871511120e151860f01461102227ca2508de217a1facadf12790f9e56f800c87cb0f1c106853f27c650243d6856d039626cc1f3875f26e61c4c41083e487cf26cc3d6853f0ada072c1e3820d27c60054a04861d12f20f9670983dd810e2a22106c5bd071100368ce919b22aa463c8bf85a90cd608342fa800c876b1904964439989da2a2c5474169978e2a9c5e281691741003e00780808017002c1ee439780161a5204fc00b013d04860058120872b002c47b433180160cc208ec00b023905260058148834f002c0d3439380162382049c00b01250dae0058904869b002c3a64333801626d20b3c00b02cd0016005800485ff002c262426d801609b20f1c00b03c50be60058eb0858f002c6a1429f801633d208fc00b023d074600581d0822f002c08b41638016058a09dc00b02750a76a358483230509f64a0846d14c505ee140817a84f752f441e88830fde23bc1fa93cc80af07c402b4279868e2b0451a426987ca001a133cf0107620b7c345831284c30b7c78041e189fa1b2ca3541d78f521a9c365953c839f193442f4025a6f2009448041b384ae001c0e781b303ae3e8413082c683af06cc13d82c6839f06cc13c82c6836706cc163827f04ce44f20d9cf971f6a09a416341538d1e0e1a084d479120206ca078d42d02a6288206bd09d039e03c484880d707da24cc84940d7a0d6042402980d7213e194484e8403213212b4253800901ae427c84d87671c69035e0848433213a035c201909881af042406b81cf085201940228079095a12541ff800902ae30ec83e86e317c1073e2038f7e81af0fb484940cba622294203bc04904221ff403b82fb019607540ed8127086a073406784950ad1033e06d823c81970bec03b821100921ff407c81db03aa032c067828b04ee035c3b2833325a1035e09394bb26824da2067c0cb01f203643aa40cb85f6084402487fd01ae03e406d80d903b607343168a05048e4c1452c40778422012409e87fc80e7203445787c8806319544d58ae4801b0ed440c400b80e6002ca4380ca80171e443bf865f00160e641c98ef500ee033c3c6877f142a01cc018804f0422002c3c381e1039e0e5c1cc8393275201ec56f8a790d7e3a1c00684ad095e360448194ab14e6040a067c00b0f2207843bf81cf07320e4c082849e80e701cc0054031801601dc3c8877f07320e4c21a8d77093d002e7128e4900ee032c1158395039e075c1c982690062388414e800b06060bfc1428e29019e09f43548aa8801700c4710829d1a920d3471d80cb0b9201dc72885a30dc61f2446a88d70fce20443398d8905f638a468d8d07086a10ac21b800a853b032c1158301060a0a1424b403180ee0a7425c829d0062032c18d826904560e540e781d7072e0e4c72895150dc62dac14283071c52526c9be429d81960c6c6a4829d07ce394214ec0770efe0e5c3c684ad142a00343738165159501de4fe83f900ed01ce065822b07320e4c03940778f0e0e543c8877f0f1a0e641c984a500ee3854a8b93f30cb235dc4ed4077894a01dc4fe80cb072a0e5c1cc8e291be64b8c71b93f32a2e0a7c14e8e4d1a0e164401082f91c420dac18d8e2486d70e541cb8393173e2e841b5836d089d129672480771411127e32f8ef4892f5454554407780ee032c115839907263924142807280ef0e5c1c98e8d061201da247c0d5000e35543824477886e06f2211c72301410fce1f9819b033240c21f9c7cb24c50fbe39b857317ee15d20cbc19b032e410a1b8c0f306e10fa6087866b15190f96018871e87ab09cc9cd41338a9204ca1d9cd5507c90d6e00989e08523080c14841bf806206fa1a9c4fb11cd08be06f84228307060c117401780a6005a198c6df062d0bde34f88a88573085c4e94271807e24820a4c1fb029109563cc83e8846f0cf44f742158832134a0f3c50d07aa52b20ecc4fb091106ee32885aa82671b3440240d187e6312a008c6b50021010627d8d188023010428087ad0a7e010400893cb039a530431285ff042a03443c48723132654241d9935f258a078c56f8115822a48841f78fc8822b0fb42038fc481a314fca6087ad00820044a8481630ec60dec31285ff053e))))) (q (q (q (ReplayFast.packedGroup 6 0x2740bf8373013a05fc08a8375030208dc9a38be50b3e22941e2800117d6066c5d586bd0676179c0d98a0d08da4aac5288109146d045611b818117da02740008beb03362eac19d934717ca0b7c2f381b309e608ac08a418182fe08dc0cd8bab013a4d1c5f2800117d60ddc9a182df156216140c0419b813a04b40bfc17f068e2e0c04e417f82fe066c102818716a6512c5364205813a1ee4105820527ea10e411a420b8496027400380010462082c52983451e9d082e00086bf0f72063c164820b0649092e04e8a23268211b4557419b833608de14e809c84174b64a25860b0c4627020cdcab102fe294404e80011df60d140038f6e82ff014c0bf8be5030f4d0404e417f80a62edc0b88ab1013a00045f584f7156e029ca498bed06de1aaa0bcc3af013b02740298eef067e05e40bf84fd04160efa0bcc09d00a605fc17f846b013a001c0298eef1cc60d1c0bf82ff030e07cc19f84e50eca08ac5e28b6117d61e840bc8bab0b66153c11b889d03364e1a0bcc09d00a605fc17f8341067e13940038eef1cc60d1c5e2942517da2fac0c38ab7014e32043b284a9056e2aac130824b03ea05e476786910b02181c28d878517bd07d602981c903f628ec9ff87d0830f02740298aa715260b54558417f813a001c02993351ddd05e60038ab719024ffc67f40f7949a14742ca409d9c26196c04e8e13293e099419283b5244e10a41a08a16813b384c09181368003095c00380010366027452f92ab0f6a093ca8585e8813b095c003855d18720c0c6e04001813a00043da8234818f095c01d934b04b902fe2348a6c813b1ed476992b28003027412b93a70001027602988e2810709e40c38bd50b3a0a6ca00403d8b22074c0ed8727072e0a6c1b2401f8e8a007c01e83630f6e0514029846d0de100f63a28053003e1bc40418483013a1b4c1959331018e00f2041c1f503de2a9a01ec09d09060d3c6ab832b0cb6182c0298745003e1bc403a817f002a00f40538083153e0d0c5528ab50e0e12f438580f710964fbc038831f0a360a2c1468179048e08941138aad08621c62041c03d069e120c04e8745003e05fc369865b27e6014c378801527e2020c31f80be807b1d1400f83e127e2051401e83691a9500f603a8745179205fc5d8870b007a0cac92484e50cb6182c04e848300a60054535851b0c3618840a0830487c31b041a7803d013a01d43a2801f02fe196c19592490c16014c3788343154a2ad438384bd0e16212c9f7831f0a3605e4a138aad269e360a195c65b0c16014c3a2801f0de2120c04e807502fe1b4c00a8ab317de2f1c5cd8bb9104607bc3cd9505018e1c2c42593ef0a360d3c360831f02f22f849e481410c361884218830594f625e2135d30507c2175c195417f813a05fca11954a82ff05fc04e803d09060de4aa58c4518fa17ec123826a807b00f404ec01f013900f62418053007a0c34182828d08ee518a01ec65b090600f414282470d4a184201ec03d299e1b543688610892346ac4b191a6807b120c181822506120cb433e80b70079120e00f8745068111de12281548743522c1bc83a087eb005c9d843e7914e29ba1f2c5a90e6a17ac45a88b3115e4c6c837860c87af194c3289044876b0704a4f947906490e9e13c8972869b0d34133435b8bae0f5c1ad8026871f017c22e42c380a60b0c03f43898302290a1c2c30905790e0e029801512450d4e1b187b7064900e601c835286fb21e46094353919a203c3f3880710e21bac973852125dd081e103813a864f175451441d1802a00fc9798f13112e074448380268647014c00a876e805300a4a72431f805250da0e3c029038d0ac601488ac80eb1ad403a40bf817e201203ac54b028201d41c2831680eb55a40a08075070a11da03ac38502820ac403a831f26c20df4a3b81bc856355a42dc814105620e141cf8c6f0c3a2082161c0650515099e3d483a680eb152c1c2956900ea03847ed40758562152c1c2807504ce005418b88450586090409f92f30519032e065846d08de2f92158c14105620e1454c42b182820e1418b93751505099e05e83850a8109864ca8490819f033c0814255a78608f20fed23b0c9a48e20bdc17b23a5060651184f703e607f412a889d24ee146c0c08a5507060d1c28f8a4d0e2a0ac20c0d2770a36210428e8347149a060448942558d7a0cf40a5879f09ee1fb441d88dd29460c9c60b807104560a2c51941fd8f3e13dc52381fd0fda237402b8407063107f652381fd14aa213c45e83230f56188c11a41fd867a13dca128347028207f4526851d1d9e4e1c1b4889d1076237413341fd867a13dca128347030214cc12a85151b1607f423a8a4b13464e1a12ac33d02961e7c27b81f30e4229141b68f3f080e29720fec4f7284a0d1c29981810a2a362c23a8a4b0ff652b439c8855110907de5218a230246157c0fb8a4706460d4c32f83470f5629540fe851d149a146419241fd867a13dc76793870b2a0da444e8a45137a20ec13041f78d7a288c19e84f703e60e3c091855f274e29540fb87770f722944536864b0c12095452641f7944613dc965836303fa29441a386530a4607da1a9c33d09ee048c523942514aa0e24191c55f14a23bd4536839111d50bfe5af8be505aa2f0a14ec12327d9069e0d38386850f038c9e74249937e2302106c18f0261078e1a987790eee) (ReplayFast.packedGroup 6 0x31400c800704ae030ca318053060204848f7818724ba497c8a580630636193c1ec8c308243006400e946309121afa061c00704ae031414d80a1235646bc8d691a913fe4a7c1f24019807a031400e84b90dca12d4251829b008a01e400c806510fe001c12b807b00c62f6c1fe8d0508861242031d25d24be496c93085c7234e193c1f2403d8536007425a84b90ece028437284a3008a01e401e801900ca018c97d887f04b62df45c58b81079a49449278735249500f600e84b90dca518c029829b253e2faa00ec045003a01940908080803b030c00e81210575007600380c305360c5c25084b304ae00f406b925f2206495c00e8abd29e900f695a80450142030c18b85bb094212cc01e80d7073204941f9403d80f221fc00c803c824b035c061824f256a0c5c259839903320992090c0a100a612241df403d80f233a412f84db0242072c3c0803d061d030e050829b008a01e4061806507b20f6c727835b024a014c05a853105820252092c93301870314050829b008a196c94f83bf268214e424488250ace253497987790bca217c16640a180f2030c0928157057a0f1c022842b086a1a7c48a80a1097e123424288ab12e9028621589150f12011425185af014204642e98270857b055c09280c3008a01e424a83c7085616bc48a8007010209de07d80b50415055e06180450856245468e40a1814202d41934125894201e406185bb08560114259891502ae12b409284b90536196c94f82cb00f233ac352835f0d3e02bc96240c3857a01e42df80450536030c2598441083a106c25084ad084612e4092865b253e09da165d25b0806498a13bc6af19220e12061c04505360af42df865b018a01e406184af129e4ad404a841d0836106448c82770a024d04160d29f10bd09de24a84a70536513c32d80c5000e0a6c12b929f06be498c932914d24b21b8c13b40c38536196c06181258a7212242b4856712660734ab340c3857a1b9437e829b289e16fc0228079024a1b24251841d0836106421183010b5e0b0443580c2858312d403c8065027e2f6c2e6925a824b0af437286fd0b7e0a6c0228079062604942138915253e32942368a7f01b610045138832824b110425f841b08320494a1e8d191156107a15ec3c7057a12bc2568316857b001c03c804505a2107420d82cb0942108c25c84270582114c27382bc858301e402282d1083a106c16584a10846109c040892f1266017c49582c10ef61a742b38bdb11950b2e168842705aa0bfc029863705950bfe03c804505a2107420d842705aa128c211825705364a7c5ec82ff24be40bc92d92610dea440a17fc4ef15610b5606b81bd057a0d1c20183f285a3011414d894f0d92110448a80d70966126c94f865b1a3a048c18588f30dc22faa166c18705a2462a14dc433085210dc2db829b095a12bc24a82cd05aa0efc280934109f600346cc8ced05fe35ec031897f14050bfe00383bf136e06f451383f527521de418b8ad115be25cc0f28a2a85ab0b3416a82d780a6551c19242d5824644ec50142cd853612b421985b7059a18dc4db42cd8852134c4998454859312246bd429b853610cc2db82c926821c74244856919da24cc0e6804109210b2614d8429086e16dc16442cb9266030a058c42901610b2603c80cb156e289c067823d00f6073415bc83308010a6e219843700f2014c1fe861b053624a415e834f008a24cc97985a48537128c25c861b0c460ff4219842900f224a437286c10a220a6c201925b030e007c2e6429ba4ba498c2b08be684ef19a42e4855084cb496c1f8924a80e701cc466424f880640c2125c065071d08de4fb87d0846b2f945e2942517d908a6029951084171c1407c811c8383010c1144187a61207040c391950cb603cc1054231922a35ea105c4372049061e1188a31242e082c91991950246194c52893ed0cbe1b043db87ab149e10a40c38a55068e10cc91893c90a3a2932118c20b246648d4326865b14a1082e0298a31242e07067f38fc72466465410581c12625082e91991950ca635541058489021a08f406d812317ca2ac416692c5042a109c5ef851f2461082e9198fe71f8e0fb4499921e83c714a40f14205a6622e6a0fcd027204640b401c900083770bec064419b80ee04120bcd22d211a05e49214187931a291a0c0c18108c22bfc6328cab1b22325a0c0cae7189e32146c88c7082ff134c1df4095a56a02540f28346812b4ad404e8427094e12cc04a902b2052407c81684092022193c1f740958066025494f92132422462c90385a906e105e691d803921fd02760bc907f013a41a20bcc3f92115027604e8f7d087605e404e8f7d21160fb4499908082f302747be908b0ca6039c0038179211a10a421b801721063fc4830840d209a0a0482e82a903f220b20bcc403210e125484284ad0012100c8438653094e1df4844409d880e422a000c09d02f200040bf934116bd05fe04e8179000205fca5d86ac82f305fc0bc81811466061c238418182fe191c0bc8efb030e027416b8a4f09e60b5c1c493a7025a2e0c52a8a4503760d1a0bcc18702fe02741008007075209dca4984e502f20604165837f06e619444e0418182fe001c13b84e5013a08041d49493030e2d7c5b2837f06e60d1c0dd8b5682ff02749a0811502fe02745b080070e8a09dc2728cbf0f9905fe9d3809c822b)) (q (ReplayFast.packedGroup 6 0x7141a3851f17be048c77a8215220d07162af807517da14745ef81c504aa3bd20e2c55f02ef027c9df8a6c80af015c27a8ab080af0e6c4a58de3270e3b3c000889d06d2074c3f680571756523c1738c4517b211dc11f8ef5028607d40bb8129061e089439e93ff074228ea02bcab11bc64e1c44e87ed030e20ec0008057038a01c45f5828b045652f427e8bd883a70e6c3e88bb700ea0db45f641c5a70e227446e87ed0f4e0c6420387e4836b2f143e88a3b06d20e745e281b503a62ac46c8833517d625bc5d541b58e2e2f144a593ff17560cdc5f587610d5251140b140fd90c21bfa060cb5f00a62cba05bcad1000d01ce80390431ff240e413a8072813308cc0e2804900a6029c323865b27da1b0432f813701c21e543db87ab28ee02dc1758ac5018202644f68439036a0d94a2482791402541ca53834713ae498c90681d50dce52d407e40b7846602dc00f92d0816f196c9ba8053002a0d3c02481c501c202dc40284310cbe1edc9f68053294e04dca83865b03ee0754636828719fa01fa0ead4a708ce530c13e41c584662862061c14301850076053801c837f050ca5941b58c6e0e0a0bdc05f000d050e04f8292822b095c08a413d89f6078a09cc2130271002e30e800a82370f2c0da4119813e23d207bc7b3079d023e17383288107146c2af87150d6a224c04180ad042a0efa041c715002a29b4a2186290c121ac434f404d9a66023a011c4051f690046008804d1292008a026c011291a06a477a8143009a224409e85ce809b00440d48ef50002048c0a1831102321b3c2e7874100b209041ae401180223bd409189f1051a0002008cef502f6008c00880ca8047048c02681c50b720c3403c861b00460c04026808304c62674091954701ee541c0df94a681ef048c0ea87008107020c09187010b720c04186804d00f217f408d80230c4610a4aa3834f0d820d8407b81d5857e4b2412080dd08f103dea8394a7152a075420e8421042e295452280f7148d085e27084670c650756180804d0cfa06fe2368388823717f40918ef5008225fc313936f0d9e075406e82430a8a1cb4212811b0a29020e13181230e0216e4180830d009a01e40df85fd01063bd44bf8627285e090c0b38ade810717f409185b900f2007c0118adf0de21b1c32286190502091c39480830a5506fe13185b906020c340268079042e186c0df4217824601340e2cef5027a1b3a0dfc99d0c7106f64df8d2e82d7295455a8bed150e2fba0b1c7a90a76058a0aec2b31af5055ea228455077e1ec4169412590d608f208ec5bb0cfe0c8a047c0e7011e02a208bc05329762faa07ecbdf00a62932034cbeb08862f1c0348b5c812b025452140c39dfa2ac204fc06927c6027a050c46b0fe1027e0348075292620fc061809f0002048c1568243048208ac9d880d902ea0fd402980fd0d7e2b7c0508fe7142e129c2568105289e4dcc0e5837b12124d7c2ad40c380d201d404f8123055a08ac000817507ea014c0389493107e030c050c6bf15be02840a5816b0fd620e4a588beb08d62f9a061c6a70a8a099a050d2a5156101a61d780a1022e0494091800102ea543404f82ad048208ac06c8417266a014c35f81870a0601a41a382350cc22fbc3ac8bc68143048c1568001018a045c09281752a1a027c9d880d907ea0a9c0ab80c30bbe0282061c0712a1a052c029862f045211ac11e9363278628ea050c41700021c14153812307ea0364156822b013e045c09281752a1a03140ab82412762014c07382570406030c08e811f254a2f145f68beb05b607c42a780a109f2209c1b6873704f627720abc0e70002095c91f90fd0b5a0874405882b254a0b6a092c117024600040ba83f500a62ac41d78adf2549045e0c880fd81fa048c15681011b3e014c1df886b017603c207ec00102460ab403e823d09a621ac20e80f08187045c0df870501f9027e000812302ea04945d694bb02ae027c06193350fe1030e091800102ea04945d694bb1742055c1ce8aa327620a3c1fa80c30f521d84354837b069a099c5cf86cb0a362e9427585d1270e26445d340c38002027c0ae81c9051a048c0008175018604945d694bb1742055c1ce805317564ec4156824304820fd420b81bd070e4a7a0dec227052e0a644a3881b038a16744ac8357091a1cba0aec09f25fd030e731809f824600040ba80531756030c091800102ea0ab40628125175a52ec12193b101b2105c10181df013e1c1408e8117062a0c3c354898b011a0e1a0abc123000205d40298bab07ea4a92092c3af024600040ba805317562a8c1fa95332549048640b87270275030e2358ba8815f1e843ce8bc4814352c441c88db09f219841d88bc4812b2e8416c8baa810f1c9c01388ab07a6057422e40638002303a02fc21704ed00f629b8c0d08b50076094851b03320a8200cc01d0032125401e9347075630ac6bd85030ef2175201ec29b0cb6007400c84ad014200f400c84af0142007414d806314da021c6bd809500be140402c8ade80c7028400c84ad003a0a6c32d803d25e612bca3680af062e0314487403da356462c8d786e307cd007600c84ad095e007407c8ab901f6001c05a8330803b028400c801d09f6366428084a7095e12b414d81bd00a6035c94f834717d6267c1f986e312d50076050823c8033330c050801d09721b9425a829b007a) (q (ReplayFast.packedGroup 6 0x41e49792f3002a020440288ab00ca22da081c2e9024d03362c085910bfa0bd2049c093016651e432d80dc812702cca3c80dd18da040c20d81070c6e033404983eb0c4204dc46385030e365432083c0b328f2024c0df89ea820755e42169564816727ac059805506a5037604980551dea27aa059c0550145024e049829d13d5028e935802881274b8402ac9eb00aa048c435809f016a351c07d80f9000e01f41f588c71aaa028c06e800726823b4c28187790125028e0298029297604cc0a1811926a101566a38055016652ec51380c50896231c4fc89eb0246050c08c886b26a10156081823d00aa351c0518103047a336c06a8dcd085a54c49d487770dd2122c247410393d6048c43540a38206042405141038a4a27146a3800704ae27ac02980e700520f5c328910122d9028e21f84c901461aca06ec053040a004c1679350819b001c6a340b38166351c06280cd1a8e336c316848e819b02cc463934115bd02ce4f58123024902be0888507032a051a04bc933121102363278012801f0ab400740838b72520c4f640598a8a0e7a02bc82f15e900a602b8bed011a2f9402c879f01062f6435d8ab109d607cc4d48097178a02bc28d85470a5e49dc1a38bdf113a2264384817303ce1fb444088dd110e446428781a3175604b45db854d0b5600a42e58774815f02cc05740b98a06061a059c097178a015c5f6808d17ca01643cf808317b21aec55884eb029a252c19e834517562d84096910b176e2e641c680b3068e161c2918171113224944218029055e4fda059c91326320dfc629817d137102be02c8ab1011a2f940f9808317b202bc20383ed05c102be0468be500b21e7c0418bd9156207cc1dd409780b22ac40418bd90026364202cc05917da015e9d3805680b32fac02c834700ae020c5ec8ab1011a2f9427587991082148c44c889b1086231404b836f0e16377c2a685ab27ee2dd4335869717ee4c8a04bc7b52a162eda02cd55f00af023402b894b021a032a02bc08d17ca0d1c02b85230a3e01645f64057978a020c5ec8ab109d6004c9bd81b500ad02360418bd91562004c04b808d28122f146c884cb17d5025e558808317b2004c6eb8beb1b2205bc5e2408d97da2ac40418bd900260d1c9a08bc5147636445f5808d17be34ac33192ce811b1e6c0098ab103d20e9442688c510a221243fb81730a420f0493a81a10d1611d4094818a81072ac4041808d0195020e041809717062f1204bc08d17ca23445f58013117a213c3f6808303f602bc1df809700e20ef43f28baa815f1bbc5b0409799a60efa046c0830a7a13ec6bf4083868e07a40418bed011a2f1451d809717560cd405c8be5016602ba05cc52300ad02ce0098ddb10a221242cc85211b0a143c05380570c16102c6088be4812f020c5f68347002602345e28ddb10a221240ac80b317d613f40f080968167020c5f68347002602345e28ddb10a2227c2c3834317ca13ec09e92eb0f5e2f7a057c13d17bd025e975809717bd02369a0808317da2f941a3808d17d6161c44c8843113a237441d87ed0a161e640578bab29621af43f2822b00e2305c1458b60815f07d4982408d8d961abc3da953c8107075c0418be509f61c72041cbeb068e1e8c2af80130106228c42988bd178a524c065408389ee07a42b1819f00b3020c5ef4013811a02cc5f280012682004c057805901ba3bd2057c0b317ca02349a0811317d62f1455883430026040c5ec84f10d76053405780b9020e03343c08a3b183e1f42081d341000225f40ac8ef50406035413681028027000408a82251296004c0598be52682045c77a87050519045e04686d3000104560898beb01662f94046800126822f145588343129620144ef86b90f022f6405c8a5100b23bd4a5c80e5179d02e60598be52682044c5f58bc515620d0c5ec84f1029a02bc066810706d202e451d411381662f9411d808c81731ad43ad408d956202345d580b317ca4d045e28335068e02e45ec84fb030e13e40ef8bea817302cc5f29341178a0cd40f584ef030e14045f5880317da4f8c5e287a109de0cd45288ef50f8252e413d8391179d02365d580b9011a2fac35e80b317ca2ac40a59341178a0cd427c818709f6041e03a8bed01662f945588beb09f21e6c0ff8bd9019a14f40a0811303a50236059808d17c903360f880b317ca0e8c79f884f00e222049ec8eff179d02e60598be526823bd45e28bab15620cd40f8807517da1e6c0ff812301722fac29e814102262edc0e983a30a9e212c115884312fe2f2c147811b26be4f54302851717bd02e60598dd717c902ce066834717062f140bb8a1b020e2fac066834700022e0c09186cd28623bd408a80b9016604ca08ac0cd068e00045c18123020e2fac36694311dea07ec2af80ce820f03341a38b83038a2f12066c1e314a2027c5cc8ab103da04540a8839b022e14c4a4982dd09ee2fb441388410a46041c44e8899113620ec42187f506e62edc9fb80cd0a9a377c154812b296232b20a8c1230002078c528809f178a07545f58177156204644d98bed0d5e1b346ab818f09ea210444c8843110e07d419681bd03b6054422f8bcf08ba102c480850f17be08bc4e3881b153907d616f82e71bbe2eda0f1c0e70abe032a0eac39b02ee3bd41a18142838b3a4c0bbc55f0736015c0e283470a3e2f7c0bb80570736) (ReplayFast.packedGroup 6 0x355c0aa808f0ef20bec990811480a30d3c40a404d895a0efc0ab834f012d00ce0078d7a805751c41df835105c60d3c35286348037003c2df804f0422006c48a893308aa115c17a82b901be1a942cb401b801e10a40158033009e08446bd8427003601942b3877b125500ce234865b001e00249a5804f095a129c2808107001a113ca93816a805710a432d80cb001f16fc00481c12696013c108805300f60434007803319860b241df802b144e01342148427083a106c01384791232032418484bf090e2f6c0c391d5039e475a026c0db056d00ae02985bf269601ec01982c9077e0844215802b0d4a1002019c5bf2696002400780530382013c24a84ad094e00cc0c884fb21aa1de40268437085602d401582590bca17843b9404d8066080c00684af092a003c108810d009e336c39f848f05f60bb408a4033894e12bc2568495042204349a5807b00a6002402783bf0056289c6e68033124606ec09340338b7e08443c484d914222424228894e805716fc03d804f042210ac05a805f09a6165c200400f80a64d047698201077e033c3bd842b09a500269a5804f04220024029807b005204340078495095e129c01593411da614c49d382010eee0bec485873f13ae10dc509402b801e16fc00480530052070409182ad00561404010402b8b7e07040918009055a003c25384af042204341a380530052013c010800d21aa01a43bc85e3005610dc05a92a50bca2b7a015ca2713f602dc56f402188d629e2007c00900a600a49a5812300f6330c16486bf01624a42004c933024616fc0e0804f042224bc007892b00120d4c77a400982464fb405f4003886610a407a84af092a01340018091004200d400485b10066027410f8807258621c402890bb218a19a4283847b0822131c224802b215d01462d8821f10121f0c40688af100e4b0c028403381ea008400484af092a01340018091076e011421988cd100e203c406880925861f9c3ed88af0f8600cc02e85c501ce057202ec5b1251648a4028cc030dc615ec2bc85eb08c2104a019c8cd101a22bc4038035041219a401c81110f7e014404080e7002e164c8b38c0322f500262578495009a10a4001802108660024a6e85a70fae2732004c4af001200d40488495086600cc946922f251e06643398807101e4b0c3ed889511e100ce2578009012210cc0199295247a19cc40392c310e210542bd88e8806712bc3b88008804301342578495000610cc010912b00121dc48924021812210a424a84af0866008482a905320ae19a4283803310ce22c423d84c700560fb48274033895e10cc82a849520a6141c20881b10892412482780171265008621484950866008489490fb22421b8c2d1866902221f24467887107da11fc88a84c70057096449940218066024424a84330852066401590f7004202bc08892e7032a21d43e988650152119c208402b833200cc04884950ee2369c89186e3005621a443388630fd21f7445787c300ba04d409880a9180615d408581ef01d6199433387310ce2071c32482b0805712542149123008a0fb488983ff1266014c00b825921be13ec6f28447246d000e2198437000640248008fed124e401c80590050b461f24334837c800710cc21b800320860024816903d208e141c08885a70ce622ec4038197258621c400c81b11686403c01580170bfe0d5c97982a2800710cc21b85b100e63fec04e8ff91fea1b8c33485070f92233c46b88711022120400187c480e716c4219843703f2022c82086e300e5022e46688090f8620344578807258610dc2db803920761b8c60185750e4a19c4323846119da3794806404d892a12bc2198429086e013481b9035200640cc01c8ff2809b12542578433085201340458113025242a41f690b4825316c4466880d115e04a493f9225063a4a12094c03902520fb493c411380124a1c94489652505022e88883ed223d013624a84af086610a4499801701ce01342c9808a809b414488e911b00660664088804c81eb10cc2148437022612bc94d812b026616c410f880f027a4a6c2d8821f101e1f6c1c5887b01ea0664096413d9fba06347c04133886610a47f4800904363f82096c7d71ef504ae2578113086610a47c58f791f221dc424a8f8c822712bc21b84331eea12540894129a51242d401c92808237159c2b487792a0504663288012822f4c1c11141139ed23dcc7bb80391ed5038e07182fd01be04fa066c42926de17fc32e40b385061f1c128406786ce0e1a01ec24d00ce00f204cd3a70226026431b93ec81330cfc04c8113019a553c31385fd0496134c0598a290102011421e40b3886602ca089c1130ade0c92089c0cd0ade014ca4980fdaa9e189c2fe817e819b15fc2db8621019a3b4c3bd819d099e10c426940cd8ade032a04cc3f7086e0404214856f013203344dd8a6c819b02642b780cd01f9026621480990ade525423986bf039a223ca338fd881fb3b5464540cd886e04040a7861b0bfe0b1423982fb0492033453640999daa053c2b794bb25ea02640e685fd0bf2186c9628a6c8167151421c80b3053a094a059c56f291a032c6e68a2704020b1c0ce40998f6a03f203ac77b01321eac3d6807514da207c4364099925a07443bd809902264d7453687b3016610dc21a80191afe0d5425691b1034a060208ac2790031044e049842b08a9)))) (q (q (ReplayFast.packedGroup 6 0x3c04980f715a6096200cc291095a4d144e840038032000c01f805503b2366201fc0db0032080c0018055008a0124003803f08b235549a0820b009a299c124819315bd013606d944b024223fa024c0db19b6006600c8045800600ae01092d080330064a4980408033001c00c80030125006611e80190006008412992d10a060ef410080408033355403d823d01b6000c010807104a64b442728503150a00dc20f8201009214c476980a705f205241b4879500e61c12001c0190056000c020c053005211ac0a2403780a60f7a00cc01919b600dc003807b0056000c56f80d50406011425387df0ef215b201bd3e30056000c004845314d212cc25a86d715bd00ae9a08201019e00660298019005210dc01091e1000e355407c80fb08c205ec05a84350856461c38291db2392047c02b91ce803300241d6802101f210dc1f6802b0c9a47140bd80b50856519c07f8248800700848cc8009000e095c0298403030e12b400184af094e12540bc864d00510046203800d801a00649238011220a3484003400d80ce006c01b9267001a2b2201bc60b003600dc008828c806f0134008910504de46aa008c01b002200647e78067003a499c07691aa803b0054006401180ce021493380152356004403790308023004492a91ab248e02149338015014e00dc0798091087a02ac2a287d312924b0c8b48de5089201049264011a356021493385b900ce17f4218842d2062498c00a801d0c4e004406b40858c164a7c03fc01b005101be21880e11dea4d1c4dd83be80cf00848d54041a5864b044168de50552111ca33914e80770da413c82a514ca543200fc81b05f611da00dc65b002b005401d8c6d0852024a00ac15f002a55ec01d84330125005601d80930076188c2148c6d0c4212bc2198003086e014c0378123064600549a5806700364d049fa811d0d0e072ca22893d1b6a010200ac323024612bc0298015051a125425687ff127a0bec177801f18020e9a037c03b085231b416b4067a696297c34640038012000a020c03108c6289201dc0670082519c037803b095e10dc2198429092a014c063828b000224f4346954726820ad2037c041000e0194029946700fd010631b80670082001c9f6806f2aa6176c36d942d018a014c03294630c42186c308871b19fa2304072944b14c20de41ac82068007001c12b8071000501be020800700a6019403f4041810a0a2c042808b0b7250b403785db0c6e014c00a808f0d82089430d861112461c6c1788cfd0082512a047c08b0b72019ca1684d50772176c30d86110d8228e467e88c105f6512c1ac840f0d11022e14680858c6e188c03384e500a6554c0428537007606cc21b8433095e10a409b834f27da223c0ed82fd065e1da47b787d8810b019c04288ff28a6135c1e892ab065a512c179861080eb08944024067867e019c0328053002a022c04785db00ea254421494630309023e142808b80ce16e40e082c280cf3b5414583f728ce014c00a80cd0c36019a03ac07500de014ca31828c80eb176c310861b14b61842020c1391c110036020800d0195019e2ed88f9272a50b2020c0cb0b6e10a402084fb291a06a400a82f70145010626584690abe0f2421985b719da5234aa78067086e10a400a8a9b0ad2159c0e481cd0ef2029402092c5100a0f9c2278187147e0b8c25c84a102a602740f29209241a407c057920680cf10dc21480150b6e553c67684330792019c53688a7017e29a499081ff095e12543bc81b705fa01040be8015127a113c40283dc80cf038c962401b862a006c02984ad02ba0b1200dc30f277a10a425084ad00ea005421985b70352019c1e4801b14d9019ea608a690ad207240334075886612b422993bd0d4a11f422683be80d308442dc886110b6189a01ed4790079008604f802080bf03640808cdb018a514c11e402790d619e40494003895a000a010c021004e01261009341019d009e0108053005211ac2308a79180e2e4a010c0210246000402f828b28ce036c96284310042017c000828b28ce036c0918e5314ce33f41228027037e014c0148feb254a0a3412481610092246c0e1405f804e014c014812310d611845c9402181f2000403d812300a6008402f8437291a10c44bb80dc80bf009c13080b504d2000403d807d037e014c01492a503860594948805f0b821404050405faa1a20144ef8779143d008601393e300a60084014402780d202f41d980f9000201ec03e807129764d0435f8ed30ef21e5429883690402524c0298029014e017c05a867d004e01cc155850301324a42039c34700a604ec14f816d13ae12740c481e9175220c45f3862f26ed01a60008201020a14c403b828c80c3190c0ba405d97b602e2028c7c910f21ada008d5730021013694f8b6080670a345b1402b80a600a200dc9e512e10026007801b085608c400d8233001e00244998a6d1af62b1403a93208037003c2df80090382006c0158033009a129c499842906a2003432d8469099620946bd805105f6055441b9527030101460ee8180809b00cc015801b001e002437e82e30852196c5374033861a0c2400484b3069500ae00d800f0b7e00240e089330066330c015846907fa14e4537811b05c620dc25c84a1127900ce2df934b00660184004800f003624cc0e08495095e129c49e804d08d2132c0068051089e) (ReplayFast.packedGroup 6 0x4d0468b807f002a008623780208047004c10c81df000200fc049400b80fe11bc005400780fe00640088661003500060038001181e007c01a80231575007e25680028037006c0614019803600da007c01b001d004e00d802a8023006c00c400d801200d2001c003001a001610c80388007003410c8031003e46640028003004900168f18fb500b6203c3f3802f0b62182c014901b009610d40098005004e457c839801102c20832014d1e30c163ed402d880f0fb61f9c0778a71005200b48e4842723b5007e00d800d0432297c146801f16c100c637e82e30065007e001864d00490036006801f001200c42038fb88063007c004800d006200d620384031f6100c600f8009001a000c0128969095e1254253840700623dec7d78fb30dc604443e4805111aa141c3f38fad0d0210ac7b6401f801a000c012864d0072007a019ca5f006500368769199001a00d2016c5c520e50036001802512d200247da91e3095e129c24a90730026476c8e78161005a0fa4476918505f6003201ad1d50012008a014c02700523ee42578048805312e46074027895e12ac24c80271b9e0864012868b236e46cc39a866900764632013c499095612bc012800704ae345c8db91b30e6a1bac01a8027202900960128fb7080e4782012d1e1005200943614029a3760fe48f040158062463400a801b0089005600a921b0ca600a2018c031001200e4018c03d1f86000c00d80311f49007e1468a5f003d00f61e18a16801f05a4007403b9b1a439c8de8fa90d3253b402d401d850a002414540038006007201cc00302b900de00180948057000c06540278006011a012c0031265008600186f08033000c22140178006389a008c0030111003e0018a468017000c5204005822e2072001c003000a00e2001c00b0006003c4d98010801f000c298800f0042006401b40118a62003c01080408007005c0018011004d005e298802100a602cc00b853104f2003c012802b00761e242698adf00c20b9c4808360805714c415280210ab21c0c27b834300a618ac13c883f0f061c84269815b0816158c44c888713c5009601287810eee034a012c01700063d6429882790086003c015803d09a6000c01282388087000c2c88bd505de072497f8e08807b01e43c184510c76190c0d68e0905de1002015c53104f201e4015886b02121e243c1822d007606b41f1402b804214c402980b2801f00ac01c803d009e00142df82110042014c25384ad095e1254189800f086e10ac53b80430642140c3c9944509a5010e0108053086e10ac05a8a7706421e4c20082f1010d00f60c38003037100e6001828d002f005c01080c0802f002c0108053007206cc0148043255600f451b8339002d010e02681b3042600e400194bb136601540218a3d04f101560028380809b06cc01c800306824c3429b804d2696024a026c003025d010e006827f004d00e60018a5f00064d2c50b4021808600e49a590d50ef61de424484ad09f614e40c893e3004200149a3821100a6003c2158437016a134c03a81810bc20c82021c02100a900e601c8003051900e601c820307aa17640018c8104e60ccc0358203000604048a8826d01761f7a01cc03900060a24a1d8101017602d40c890d511ca1de42f240398086000c029800f05122d840d7802b086e12b424a84af086a02740bc81fd0c9a06ac92080392455010e001825c8013000c021808100ca0024049403fa85a0a12013c027007e3f42013c00d0036009a01fcfa7004200745644027811a3e9a00fc01b16c1004e8f091e30e6a476a002c0050006014c00980312332101c7d240138006004c9a580628027001400f800302020c24009949300ee32048a8813b040602b41bd8211044e0a2c013944b0889009e0298cfd186e21ac49d893f04ce2a5c074401f80260014001915106123d742a293728027000c0808005007e009c0018053060e007c00981c31fd605840a1401f804e00fc1848077000645440d3830705f604141018c81042201341138057119211dc4bc8a570442026c533801f04d6040c9b480d080af2b7ca2280550856134c22240558006303a026c0032696303a024c3fb2379011690e8119231900fe01380050006014c015800f061201dc018830705f602748a8919b233a45fc8cc81a7041e043c335834908560b948c883b70be610d4a93857c80634a940094027800608040cd800e802f2ea42328ba2800b005c0028030802f009c0058053000a005c00188df1902020a013c0032a31002e0019480800b524c2dc8211007e151448f94930ea61d2c2dc821105f613641c9886b09a601b400284310bfa059c0058645004e017201fc545123e1d4c3a580530c3a13641ca836b02c624ec02e403180a616e407e402780a6217c001803708c244b401840198d52016436c400f8202000e00c823d000e000c6aa8a1100061abc00c823d09a61074001812510b2001c03e893f0db2003c07883ac801f006411e841d0836036c9dd800f1b9a000ca5d805300be01a4a0f89ed06ca00a411b929e801f000c00394bb00fa006401080fb01f202d405e8d5504d21c1411e8493023e009c026941f19fa0eb40078a1109a610c421784c306121d84500818304f1009e00c823d004e000a00cc007000600fc1d6807b03be1ecc10193e7285a0064049403f80f6000c0ef8203131e)) (q (ReplayFast.packedGroup 2 0x54005801d0456007c004800700063f32004c0710012003c002401f8996004a00cc013002a002c2658ade802b01fc00a8019000a002400f8fcc8033004c2658017804201fa005c6d3001500561538016800b438c0008219000a0a32007c07f0036004400c800f09f2178c14a4005800a008c21d801300e2) (q (ReplayFast.packedGroup 1 0x40018007030e330c0049199001a0012004c01109f2006a003c0031986005a001c01d0456005400580130032000c2658009095a001c7e640038032) (ReplayFast.packedGroup 0 0x132682)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34630 : (runProg 6 (evenMask 217) (s34630,get4 s34630 0) p34630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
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
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h76 h86 h88 h90 h92 h100 h102 h104 h106 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34630 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R Z6905 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4684,(R Z7631 u116 116),(R u79 Z792 79)⟩,⟨(R u36 Z1834 36),Z5462,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2739 113),Z6314,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3719,(R Z7109 u92 92),(R (R Z189 u76 76) u100 100)⟩,⟨Z999,(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z7805 u116 116),Z999⟩,⟨(R Z2108 u42 42),Z5835,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2953 113),(R Z6470 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3966,(R Z7237 u92 92),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),(R Z5056 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u106 Z2280 106),Z6042,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6598,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z648 79),Z4248,(R Z7491 u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),Z5301,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2526 113),Z6170,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z6740,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R Z6972 u92 92),(R u65 Z28 65)⟩,⟨(R Z888 u26 26),(R Z4733 u76 76),(R (R Z7657 u92 92) u116 116),(R Z888 u26 26)⟩,⟨(R u102 Z1906 102),Z5606,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2791 102),(R Z6350 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,Z7127,(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2170 106),Z5867,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2997 106),Z6496,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4052 u76 76),Z7279,(R u65 Z449 65)⟩,⟨Z1350,(R (R Z5087 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2358,Z6079,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z6659,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R (R Z4294 u22 22) u86 86),(R Z7513 u88 88),Z694⟩,⟨Z1628,(R (R Z5341 u22 22) u86 86),Z1628,Z1628⟩,⟨(R u49 Z2542 49),Z6200,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),(R Z6776 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R Z7031 u116 116),(R u65 Z63 65)⟩,⟨Z949,(R (R Z4784 u22 22) u86 86),(R (R Z7686 u92 92) u116 116),Z949⟩,⟨(R (R u102 Z1974 102) u104 104),Z5704,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2850 127),(R Z6383 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3816,Z7163,(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),(R Z4980 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2186 106),Z5964,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3035 63),Z6539,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4112 u76 76),(R Z7332 u92 92),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1412,Z5178,Z1412,Z1412⟩,⟨(R u102 Z2389 102),Z6106,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3200,Z6682,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),Z4356,(R Z7535 u88 88),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5368 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u116 116),Z6234,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3318,(R Z6818 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R Z7070 u92 92),(R u65 Z116 65)⟩,⟨Z975,Z4853,Z7726,Z975⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5749,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6414,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R Z7202 u88 88),(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),(R Z5032 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2240,Z6008,Z2240,Z2240⟩,⟨Z3085,Z6566,Z3085,Z3085⟩⟩,⟨⟨Z579,Z4180,Z7422,Z579⟩,⟨Z1495,(R (R Z5205 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u40 Z2465 40),Z6139,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3225,(R Z6708 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z754 79),Z4512,(R (R Z7564 u88 88) u116 116),(R u79 Z754 79)⟩,⟨Z1817,(R (R Z5410 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u36 Z2655 36),Z6274,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3412,Z6862,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R Z6914 u116 116),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4696,(R Z7637 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1838 36),Z5496,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2750,Z6326,Z2750,Z2750⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3735,(R Z7114 u92 92),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z4916 u76 76),(R Z7816 u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u106 Z2115 106),Z5854,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2961,(R Z6479 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z406,(R (R Z3985 u22 22) u86 86),Z7247,Z406⟩,⟨(R u90 Z1332 90),Z5071,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2302,Z6052,Z2302,Z2302⟩,⟨(R u63 Z3127 63),Z6610,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4261 u22 22) u86 86),(R Z7500 u88 88),(R u79 Z659 79)⟩,⟨Z1553,Z5310,Z1553,Z1553⟩,⟨(R u113 Z2530 113),(R Z6178 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R Z6752 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3546,(R (R Z6979 u92 92) u116 116),Z35⟩,⟨(R Z913 u86 86),(R Z4749 u76 76),(R Z7674 u92 92),(R Z913 u86 86)⟩,⟨(R u102 Z1956 102),Z5630,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,(R Z6358 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z269 u38 38),Z3769,Z7137,(R Z269 u38 38)⟩,⟨Z1130,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1130,Z1130⟩,⟨(R u106 Z2174 106),Z5871,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u90 Z3004 90),Z6516,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z459,(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7287 u116 116),Z459⟩,⟨(R Z1388 u92 92),Z5116,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u106 Z2375 106),Z6084,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3184,Z6666,Z3184,Z3184⟩⟩,⟨⟨Z706,(R (R Z4301 u22 22) u86 86),(R Z7518 u88 88),Z706⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5348 u22 22) u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2546 49),Z6210,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R Z6796 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7038,(R u65 Z67 65)⟩,⟨Z960,(R (R Z4791 u22 22) u86 86),Z7700,Z960⟩,⟨(R u40 Z1978 40),Z5728,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2865 40),(R (R Z6390 u88 88) u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R Z7170 u116 116),(R u15 Z309 15)⟩,⟨Z1188,(R Z4988 u76 76),Z1188,Z1188⟩,⟨Z2191,(R Z5976 u88 88),Z2191,Z2191⟩,⟨(R u127 Z3049 127),Z6550,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4122,(R Z7342 u92 92),(R u15 Z517 15)⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨(R u106 Z2393 106),(R Z6114 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3211,Z6687,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),Z4428,(R (R Z7543 u88 88) u116 116),(R u79 Z742 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5372 u22 22) u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2598 49),Z6244,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R (R Z6826 u92 92) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R (R Z7083 u88 88) u92 92),(R u65 Z127 65)⟩,⟨Z979,Z4878,(R Z7731 u116 116),Z979⟩,⟨(R u40 Z2040 40),Z5823,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2920 49),Z6432,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z356,Z3873,(R Z7209 u88 88),Z356⟩,⟨(R u90 Z1264 90),(R Z5042 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2248,(R Z6018 u116 116),Z2248,Z2248⟩,⟨Z3092,Z6572,Z3092,Z3092⟩⟩,⟨⟨Z588,(R (R Z4190 u22 22) u86 86),(R Z7441 u116 116),Z588⟩,⟨Z1500,Z5236,Z1500,Z1500⟩,⟨(R Z2502 u104 104),Z6150,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3229,Z6713,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z759 15),Z4544,(R Z7573 u92 92),(R u15 Z759 15)⟩,⟨(R u36 Z1822 36),(R (R Z5414 u22 22) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2667 36),(R Z6282 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3420,Z6880,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R (R Z6947 u88 88) u92 92),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4712,(R Z7641 u92 92),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1893 u38 38),Z5506,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6334,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3745,Z7118,(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),(R Z4920 u76 76),(R Z7846 u116 116),(R Z1045 u22 22)⟩,⟨Z2135,Z5858,Z2135,Z2135⟩,⟨(R Z2986 u42 42),(R (R Z6484 u92 92) u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3992,Z7257,(R u1 Z415 1)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5076 u22 22) u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R Z6618 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,(R (R Z4266 u22 22) u86 86),(R (R Z7504 u88 88) u92 92),Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5316 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6186 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),Z6760,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R Z6989 u116 116),(R u1 Z39 1)⟩,⟨Z934,Z4764,(R Z7678 u92 92),Z934⟩,⟨(R u102 Z1960 102),Z5650,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2826 63),(R Z6364 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3794,Z7144,(R (R Z273 u22 22) u38 38)⟩,⟨Z1148,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1148,Z1148⟩,⟨(R u106 Z2178 106),Z5915,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z3008 106),Z6526,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4080 u76 76),Z7296,(R (R Z482 u26 26) u42 42)⟩,⟨Z1393,Z5137,Z1393,Z1393⟩,⟨(R u106 Z2380 106),(R Z6092 u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3189,Z6671,Z3189,Z3189⟩⟩,⟨⟨Z716,(R (R Z4306 u22 22) u86 86),(R Z7522 u88 88),Z716⟩,⟨Z1659,(R (R Z5352 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z6218,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),(R Z6801 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7045,Z88⟩,⟨Z966,(R (R Z4796 u22 22) u86 86),Z7704,Z966⟩,⟨Z2015,Z5738,Z2015,Z2015⟩,⟨(R u40 Z2875 40),(R Z6398 u88 88),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3845,(R Z7176 u92 92),(R u15 Z318 15)⟩,⟨Z1192,(R Z5006 u76 76),Z1192,Z1192⟩,⟨Z2214,Z5988,Z2214,Z2214⟩,⟨(R u127 Z3057 127),Z6555,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4138,Z7365,(R u79 Z550 79)⟩,⟨Z1469,Z5192,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6124 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,Z6695,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z746 79),Z4460,(R Z7556 u88 88),(R u79 Z746 79)⟩,⟨Z1808,(R (R Z5395 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2610 49),Z6254,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3345,Z6837,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R Z7091 u88 88),Z141⟩,⟨Z983,Z4889,(R Z7738 u116 116),Z983⟩,⟨(R u40 Z2050 40),Z5827,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2929 49),Z6448,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u40 Z368 40),Z3880,Z7226,(R u40 Z368 40)⟩,⟨(R u90 Z1271 90),(R Z5047 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2252,Z6026,Z2252,Z2252⟩,⟨Z3096,Z6584,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z621 15),Z4210,Z7462,(R u15 Z621 15)⟩,⟨Z1516,Z5264,Z1516,Z1516⟩,⟨(R u49 Z2509 49),Z6156,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),Z6720,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4632,Z7587,(R u15 Z764 15)⟩,⟨(R u36 Z1826 36),Z5431,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2705 49),Z6292,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3439,(R Z6889 u92 92),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z6955 u88 88),(R u65 Z24 65)⟩,⟨Z864,Z4720,(R Z7648 u92 92),Z864⟩,⟨(R u102 Z1899 102),Z5597,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2781,Z6342,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3758,Z7123,(R u65 Z225 65)⟩,⟨Z1064,(R Z4932 u76 76),Z1064,Z1064⟩,⟨(R u106 Z2166 106),Z5862,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6490 u92 92),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4028,Z7263,(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5083 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z6628,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,(R (R Z4272 u22 22) u86 86),(R (R (R Z7509 u88 88) u92 92) u116 116),Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5324 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6194,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R Z6767 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z7023,(R u1 Z43 1)⟩,⟨Z939,Z4776,(R (R Z7682 u92 92) u116 116),Z939⟩,⟨(R u102 Z1970 102),Z5662,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2841 127),(R Z6372 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,Z3810,Z7159,Z284⟩,⟨Z1168,(R Z4955 u76 76),Z1168,Z1168⟩,⟨(R u106 Z2182 106),Z5954,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3018,Z6534,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z491 90),(R Z4102 u76 76),(R Z7311 u88 88),(R u90 Z491 90)⟩,⟨Z1402,Z5147,Z1402,Z1402⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6099,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3196,Z6676,Z3196,Z3196⟩⟩,⟨⟨Z720,Z4320,(R (R Z7528 u88 88) u116 116),Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5361 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2574 113),Z6226,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3299 127),(R Z6805 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z7051,(R u1 Z102 1)⟩,⟨Z971,Z4811,Z7719,Z971⟩,⟨(R Z2027 u104 104),Z5743,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6406,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,Z7186,(R u79 Z334 79)⟩,⟨Z1202,(R Z5010 u76 76),Z1202,Z1202⟩,⟨Z2235,Z5994,Z2235,Z2235⟩,⟨Z3071,(R Z6560 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4160,(R Z7401 u88 88),(R u79 Z557 79)⟩,⟨Z1481,(R (R Z5197 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6130,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,(R Z6702 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z750 79),Z4484,(R Z7560 u88 88),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R (R Z5405 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2635 113),Z6262,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3376,Z6851,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3704,Z7105,(R u36 Z161 36)⟩,⟨Z987,Z4894,Z7770,Z987⟩,⟨Z2096,Z5831,Z2096,Z2096⟩,⟨(R u113 Z2940 113),(R Z6455 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z380,Z3886,(R Z7233 u92 92),Z380⟩,⟨Z1287,(R Z5052 u76 76),Z1287,Z1287⟩,⟨(R u36 Z2262 36),Z6034,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6591 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4230,Z7467,(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),Z5288,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2515 49),Z6163,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z6731,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4648,Z7621,(R u15 Z768 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5442,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2727 113),(R Z6302 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,Z6897,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z6909,(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4688,Z7632,(R u79 Z793 79)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5463,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u113 Z2743 113),Z6316,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3722,(R Z7110 u92 92),(R Z190 u100 100)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4910 u76 76),Z7807,(R (R Z1017 u88 88) u92 92)⟩,⟨(R u106 Z2110 106),Z5836,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2955 113),(R Z6474 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3980,Z7243,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),(R (R Z5057 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6043,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3124,Z6600,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4250,(R Z7496 u88 88),(R u79 Z656 79)⟩,⟨Z1542,Z5303,Z1542,Z1542⟩,⟨(R u113 Z2527 113),Z6172,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z6747,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R Z6976 u92 92),(R u65 Z30 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z7662 u92 92),(R (R Z889 u22 22) u26 26)⟩,⟨Z1912,Z5607,Z1912,Z1912⟩,⟨(R u102 Z2793 102),(R Z6352 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z7131,(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2171 106),Z5868,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u90 Z2998 90),Z6510,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4054 u76 76),(R Z7280 u116 116),(R u65 Z450 65)⟩,⟨Z1363,Z5090,Z1363,Z1363⟩,⟨Z2364,Z6080,Z2364,Z2364⟩,⟨Z3175,Z6660,Z3175,Z3175⟩⟩,⟨⟨Z695,(R (R Z4296 u22 22) u86 86),(R Z7514 u88 88),Z695⟩,⟨Z1629,(R (R Z5344 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2543 49),Z6202,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z6785,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7033,(R u65 Z64 65)⟩,⟨Z950,(R (R Z4786 u22 22) u86 86),(R Z7687 u92 92),Z950⟩,⟨(R u102 Z1975 102),Z5707,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2852 127),(R Z6384 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3817,Z7166,Z300⟩,⟨(R Z1180 u88 88),(R Z4983 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2187 106),Z5968,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3036 63),Z6540,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4114 u76 76),(R Z7338 u92 92),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1413,Z5179,Z1413,Z1413⟩,⟨Z2390,Z6108,Z2390,Z2390⟩,⟨Z3201,Z6683,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z735 15),Z4360,(R (R Z7536 u88 88) u116 116),(R u15 Z735 15)⟩,⟨Z1712,(R (R Z5369 u22 22) u86 86),Z1712,Z1712⟩,⟨Z2594,(R Z6238 u88 88),Z2594,Z2594⟩,⟨Z3320,(R Z6819 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,Z7074,(R u65 Z117 65)⟩,⟨Z976,Z4855,(R Z7727 u116 116),Z976⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5750,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z2912,Z6416,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R (R Z7203 u88 88) u92 92),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),(R Z5033 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,Z6010,Z2241,Z2241⟩,⟨Z3086,Z6567,Z3086,Z3086⟩⟩,⟨⟨Z580,Z4184,(R Z7426 u92 92),Z580⟩,⟨Z1496,(R (R Z5206 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2477,Z6140,Z2477,Z2477⟩,⟨Z3226,Z6710,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z755 79),Z4524,(R (R Z7565 u88 88) u116 116),(R u79 Z755 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5411 u22 22) u86 86),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u36 Z2664 36),Z6276,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3415,(R Z6871 u116 116),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z6916,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4700,(R Z7638 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2753,Z6328,Z2753,Z2753⟩⟩,⟨⟨Z194,Z3739,(R (R Z7115 u92 92) u116 116),Z194⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z4917 u76 76),(R Z7837 u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R u106 Z2116 106),Z5855,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2965,(R Z6480 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3986 u22 22) u86 86),Z7248,(R u1 Z408 1)⟩,⟨(R u90 Z1333 90),Z5072,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2312,(R Z6056 u92 92),Z2312,Z2312⟩,⟨(R u63 Z3128 63),Z6611,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4262 u22 22) u86 86),(R (R Z7501 u88 88) u92 92),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5312,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6180 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),Z6756,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R Z6980 u92 92),(R u1 Z36 1)⟩,⟨Z917,Z4751,(R (R Z7675 u92 92) u116 116),Z917⟩,⟨(R u102 Z1957 102),Z5643,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),(R Z6360 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3771,Z7139,(R (R Z270 u22 22) u38 38)⟩,⟨Z1135,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1135,Z1135⟩,⟨(R u106 Z2175 106),Z5872,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z3005 106),Z6518,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z460,(R Z4064 u76 76),Z7289,Z460⟩,⟨(R Z1389 u92 92),Z5124,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2376 102),Z6088,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3185,Z6667,Z3185,Z3185⟩⟩,⟨⟨Z711,(R (R Z4302 u22 22) u86 86),(R (R Z7519 u88 88) u116 116),Z711⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5349 u22 22) u86 86),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2547 49),Z6212,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),(R Z6797 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7039 u88 88),(R u65 Z68 65)⟩,⟨Z961,(R (R Z4793 u22 22) u86 86),Z7701,Z961⟩,⟨(R u40 Z1983 40),Z5729,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2869 40),(R (R Z6391 u88 88) u116 116),(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3832,(R Z7171 u116 116),(R u15 Z314 15)⟩,⟨Z1189,(R Z4989 u76 76),Z1189,Z1189⟩,⟨Z2203,Z5978,Z2203,Z2203⟩,⟨(R u127 Z3050 127),Z6551,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4126 u22 22) u86 86),Z7348,(R u15 Z518 15)⟩,⟨Z1452,Z5187,Z1452,Z1452⟩,⟨(R u102 Z2394 102),(R Z6116 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3212,Z6688,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z743 79),Z4440,(R Z7545 u88 88),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5392 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2606 49),(R Z6246 u92 92),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3325,(R Z6827 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R Z7084 u88 88),(R u65 Z128 65)⟩,⟨Z980,Z4879,Z7732,Z980⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5824,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u49 Z2921 49),(R Z6440 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3874,(R Z7210 u88 88),(R u40 Z357 40)⟩,⟨(R u90 Z1265 90),(R Z5043 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2249,(R Z6019 u116 116),Z2249,Z2249⟩,⟨Z3093,Z6579,Z3093,Z3093⟩⟩,⟨⟨Z590,(R (R Z4191 u22 22) u86 86),Z7445,Z590⟩,⟨Z1503,Z5245,Z1503,Z1503⟩,⟨Z2503,Z6151,Z2503,Z2503⟩,⟨(R u63 Z3233 63),Z6714,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4548,(R (R Z7575 u92 92) u116 116),(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5415 u22 22) u86 86),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2669,(R Z6284 u116 116),Z2669,Z2669⟩,⟨Z3432,(R Z6881 u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z6948 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4714,(R Z7642 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),Z5587,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6336,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3746,Z7119,(R u1 Z206 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z4921 u22 22) u76 76) u86 86),(R Z7849 u116 116),(R Z1046 u22 22)⟩,⟨(R u106 Z2163 106),Z5859,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2987 u26 26),(R Z6486 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4000,Z7259,(R u1 Z426 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5077 u22 22) u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2343,Z6063,Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z6620 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z677,(R (R Z4268 u22 22) u86 86),(R (R Z7506 u88 88) u92 92),Z677⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5319 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6187 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),(R Z6761 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,Z7010,(R u1 Z40 1)⟩,⟨Z935,(R (R Z4768 u22 22) u86 86),(R (R Z7679 u92 92) u116 116),Z935⟩,⟨(R u102 Z1967 102),Z5651,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2834 127),(R Z6366 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3795,Z7148,Z275⟩,⟨Z1151,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1151,Z1151⟩,⟨(R u106 Z2179 106),Z5918,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u90 Z3009 90),Z6528,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4092 u76 76),(R (R Z7308 u88 88) u92 92),(R (R Z483 u26 26) u42 42)⟩,⟨Z1399,Z5140,Z1399,Z1399⟩,⟨(R u106 Z2381 106),Z6094,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3191,Z6672,Z3191,Z3191⟩⟩,⟨⟨Z717,(R (R Z4308 u22 22) u86 86),(R Z7525 u88 88),Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5355 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6220,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3296 127),(R Z6802 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7047,(R u1 Z89 1)⟩,⟨Z967,(R (R Z4797 u22 22) u86 86),Z7708,Z967⟩,⟨Z2016,Z5739,Z2016,Z2016⟩,⟨(R u40 Z2878 40),(R Z6399 u88 88),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,Z7177,(R u15 Z320 15)⟩,⟨Z1199,(R Z5007 u76 76),Z1199,Z1199⟩,⟨Z2217,Z5990,Z2217,Z2217⟩,⟨(R u127 Z3061 127),Z6556,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4140,(R Z7389 u116 116),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z5193 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6125,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3218,Z6696,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z747 79),Z4464,(R Z7557 u88 88),(R u79 Z747 79)⟩,⟨Z1809,(R (R Z5396 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2632 113),Z6255,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,Z6839,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3699,(R (R Z7092 u88 88) u116 116),(R u36 Z150 36)⟩,⟨Z984,Z4890,(R Z7760 u116 116),Z984⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5828,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u49 Z2930 49),(R Z6450 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u40 Z369 40),Z3881,(R Z7227 u92 92),(R u40 Z369 40)⟩,⟨Z1274,(R Z5049 u76 76),Z1274,Z1274⟩,⟨(R u36 Z2259 36),Z6028,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3097,Z6587,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z622 15),Z4212,Z7463,(R u15 Z622 15)⟩,⟨(R u90 Z1527 90),Z5265,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2510 49),(R Z6159 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),Z6725,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4634,Z7596,(R u15 Z765 15)⟩,⟨(R u36 Z1827 36),Z5432,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2706 49),(R Z6294 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3451,Z6893,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R (R Z6956 u88 88) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4721,(R (R Z7649 u92 92) u116 116),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1900 102),Z5600,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2782 102),Z6344,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7124,(R u65 Z226 65)⟩,⟨Z1069,(R Z4933 u76 76),Z1069,Z1069⟩,⟨(R u106 Z2167 106),Z5863,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6492 u92 92),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4032,Z7266,(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5084 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2348,Z6070,Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z6654,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,(R (R Z4282 u22 22) u86 86),(R (R Z7510 u88 88) u92 92),Z690⟩,⟨Z1606,(R (R Z5325 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2539 113),Z6195,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3268 63),Z6769,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7024 u116 116),(R u1 Z44 1)⟩,⟨Z940,Z4780,(R Z7683 u92 92),Z940⟩,⟨(R (R u102 Z1971 102) u104 104),Z5681,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6378 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3811,(R Z7160 u116 116),(R u102 Z286 102)⟩,⟨Z1171,(R Z4960 u76 76),Z1171,Z1171⟩,⟨(R u106 Z2183 106),Z5956,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 Z3024 63),Z6535,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4104 u76 76),(R Z7315 u88 88),(R u106 Z492 106)⟩,⟨Z1403,Z5167,Z1403,Z1403⟩,⟨(R u106 Z2386 106),Z6100,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3197,(R Z6678 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z721,Z4324,(R Z7529 u88 88),Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5362 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6228,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3300 127),Z6808,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7052,(R u1 Z104 1)⟩,⟨Z972,Z4827,Z7723,Z972⟩,⟨(R Z2028 u104 104),Z5746,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6408,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3858,(R Z7188 u88 88),(R u79 Z335 79)⟩,⟨(R Z1205 u22 22),(R Z5011 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2236,Z5996,Z2236,Z2236⟩,⟨Z3073,Z6562,Z3073,Z3073⟩⟩,⟨⟨(R Z562 u76 76),Z4168,(R Z7403 u88 88),(R Z562 u76 76)⟩,⟨Z1482,(R (R Z5200 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6131,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3222,(R Z6703 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z751 79),Z4492,(R (R Z7561 u88 88) u116 116),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R (R Z5406 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2636 113),Z6264,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R Z6853 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z173,Z3706,Z7106,Z173⟩,⟨Z988,Z4898,(R Z7788 u116 116),Z988⟩,⟨(R Z2104 u42 42),Z5832,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2943 113),(R Z6456 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z390,Z3902,(R Z7234 u92 92),Z390⟩,⟨(R u90 Z1319 90),(R Z5053 u76 76),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u106 Z2269 106),Z6036,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3120 u92 92),(R Z6592 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z645 79),Z4238,(R Z7483 u116 116),(R u79 Z645 79)⟩,⟨(R u90 Z1533 90),Z5289,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2518 49),Z6164,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),(R Z6734 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4676,Z7626,(R u79 Z786 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5453,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2731 113),Z6306,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R Z6898 u116 116),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,Z6911,(R u1 Z6 1)⟩,⟨(R u79 Z794 79),Z4692,(R Z7633 u92 92),(R u79 Z794 79)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5485,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u113 Z2744 113),Z6318,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3724,(R Z7112 u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z4913 u76 76),(R Z7812 u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u106 Z2112 106),Z5837,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2956 113),(R Z6476 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3982,(R Z7245 u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z5061,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,Z6044,Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6607,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4254 u22 22) u86 86),(R (R Z7498 u88 88) u116 116),(R u79 Z657 79)⟩,⟨(R u90 Z1545 90),Z5307,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2528 113),Z6174,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),Z6748,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z6977 u92 92),(R u65 Z32 65)⟩,⟨(R u90 Z904 90),(R Z4738 u76 76),(R Z7663 u92 92),(R u90 Z904 90)⟩,⟨Z1923,Z5628,Z1923,Z1923⟩,⟨(R u102 Z2796 102),(R (R Z6354 u88 88) u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z244,Z3765,Z7133,Z244⟩,⟨Z1075,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1075,Z1075⟩,⟨(R u106 Z2172 106),Z5869,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6512,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4056 u76 76),Z7282,(R u65 Z452 65)⟩,⟨Z1364,Z5098,Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u42 42),Z6082,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3177,(R Z6663 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z696,(R (R Z4298 u22 22) u86 86),(R Z7516 u88 88),Z696⟩,⟨Z1630,(R (R Z5346 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u49 Z2544 49),Z6204,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),(R (R Z6794 u88 88) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R Z7034 u116 116),(R u65 Z65 65)⟩,⟨Z951,(R (R Z4787 u22 22) u86 86),Z7693,Z951⟩,⟨(R (R u102 Z1976 102) u104 104),Z5726,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2855,(R Z6386 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z3823,(R Z7167 u116 116),(R u15 Z305 15)⟩,⟨Z1181,(R Z4986 u76 76),Z1181,Z1181⟩,⟨(R u106 Z2188 106),Z5970,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 Z3037 63),Z6547,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,(R Z4116 u76 76),(R (R Z7340 u92 92) u116 116),Z512⟩,⟨Z1414,Z5181,Z1414,Z1414⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6110,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3203,Z6684,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z737 15),Z4368,(R Z7537 u88 88),(R u15 Z737 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5370 u22 22) u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2595 49),(R Z6240 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3322,(R Z6820 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,Z7078,(R u65 Z118 65)⟩,⟨Z977,Z4857,Z7729,Z977⟩,⟨(R u40 Z2038 40),Z5751,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2914 49),Z6428,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R Z7204 u88 88),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),(R Z5034 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,Z6012,Z2242,Z2242⟩,⟨Z3087,Z6568,Z3087,Z3087⟩⟩,⟨⟨Z581,Z4188,(R Z7429 u92 92),Z581⟩,⟨Z1497,(R (R Z5207 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2492,Z6147,Z2492,Z2492⟩,⟨Z3227,Z6711,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z757 79),Z4540,(R Z7566 u88 88),(R u79 Z757 79)⟩,⟨(R u36 Z1820 36),(R (R Z5412 u22 22) u86 86),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2665,Z6278,Z2665,Z2665⟩,⟨Z3417,(R Z6875 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z6940,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4704,(R Z7639 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,Z5503,Z1885,Z1885⟩,⟨(R Z2774 u38 38),Z6330,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3742,(R Z7116 u92 92),(R u1 Z195 1)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z4918 u76 76),Z7839,(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨(R u106 Z2119 106),Z5856,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2966,(R (R Z6482 u92 92) u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3987 u22 22) u86 86),(R Z7254 u116 116),(R u1 Z411 1)⟩,⟨(R u90 Z1334 90),(R (R Z5073 u22 22) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2318,Z6058,Z2318,Z2318⟩,⟨(R u63 Z3136 63),Z6612,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z669,(R (R Z4263 u22 22) u86 86),(R (R Z7502 u88 88) u92 92),Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5314 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6182,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z6758,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R Z6981 u92 92),(R u1 Z37 1)⟩,⟨Z922,(R (R Z4752 u22 22) u86 86),(R Z7676 u92 92),Z922⟩,⟨(R u102 Z1958 102),Z5647,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2821 63),(R Z6362 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3773,Z7141,(R (R Z271 u22 22) u38 38)⟩,⟨Z1136,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1136,Z1136⟩,⟨(R u106 Z2176 106),Z5890,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u90 Z3006 90),Z6520,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z470,(R Z4072 u76 76),(R Z7290 u116 116),Z470⟩,⟨(R Z1390 u92 92),Z5125,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2377,(R Z6090 u116 116),Z2377,Z2377⟩,⟨Z3186,Z6668,Z3186,Z3186⟩⟩,⟨⟨Z714,(R (R Z4303 u22 22) u86 86),(R Z7520 u88 88),Z714⟩,⟨(R Z1656 u88 88),(R (R Z5350 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2548 49),Z6214,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3293 127),(R Z6798 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7041 u92 92),(R u65 Z69 65)⟩,⟨Z964,(R (R Z4794 u22 22) u86 86),(R Z7702 u116 116),Z964⟩,⟨Z1989,Z5730,Z1989,Z1989⟩,⟨(R u40 Z2871 40),(R Z6394 u88 88),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3841,Z7172,(R u15 Z315 15)⟩,⟨Z1190,(R Z4990 u76 76),Z1190,Z1190⟩,⟨Z2204,Z5980,Z2204,Z2204⟩,⟨(R u127 Z3051 127),Z6552,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4128 u22 22) u86 86),Z7349,(R u15 Z519 15)⟩,⟨Z1464,Z5188,Z1464,Z1464⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3213,(R Z6691 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z744 79),Z4448,(R Z7552 u88 88),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),(R (R Z5393 u22 22) u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2607 49),(R Z6248 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3326,Z6829,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R Z7085 u88 88),(R u65 Z129 65)⟩,⟨Z981,Z4880,Z7735,Z981⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5825,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u49 Z2926 49),Z6444,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z365,Z3875,(R (R Z7212 u88 88) u116 116),Z365⟩,⟨(R u90 Z1267 90),(R Z5044 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2250 36),(R Z6020 u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3094,Z6580,Z3094,Z3094⟩⟩,⟨⟨Z618,(R (R Z4192 u22 22) u86 86),Z7451,Z618⟩,⟨Z1504,Z5247,Z1504,Z1504⟩,⟨(R Z2504 u104 104),Z6152,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3235 63),(R Z6717 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4550,(R Z7577 u92 92),(R u15 Z762 15)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z5416 u22 22) u86 86),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2700,Z6286,Z2700,Z2700⟩,⟨Z3434,Z6884,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z6949 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4716,(R Z7643 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),Z5595,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6338 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3747,Z7120,(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R Z4924 u76 76),(R Z7850 u116 116),(R Z1048 u22 22)⟩,⟨(R u106 Z2164 106),Z5860,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6487 u92 92),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z434 65),Z4008,Z7261,(R u65 Z434 65)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z5080 u22 22) u86 86),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2344,Z6064,Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z6623,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z682,(R (R Z4270 u22 22) u86 86),(R (R Z7507 u88 88) u92 92),Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5321 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6188 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3264,Z6762,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3560,Z7012,(R u1 Z41 1)⟩,⟨Z936,Z4769,(R Z7680 u92 92),Z936⟩,⟨(R u102 Z1968 102),Z5652,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2837 127),(R Z6368 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3797,(R Z7149 u116 116),(R u102 Z277 102)⟩,⟨Z1155,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1155,Z1155⟩,⟨(R u106 Z2180 106),Z5935,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6530,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4098 u76 76),(R Z7309 u88 88),(R (R Z484 u26 26) u42 42)⟩,⟨Z1400,Z5143,Z1400,Z1400⟩,⟨(R u102 Z2382 102),Z6095,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3194,Z6674,Z3194,Z3194⟩⟩,⟨⟨Z718,(R (R Z4310 u22 22) u86 86),(R Z7526 u88 88),Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5359 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6222 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7049,(R u1 Z91 1)⟩,⟨Z969,(R (R Z4798 u22 22) u86 86),(R Z7709 u116 116),Z969⟩,⟨(R Z2024 u104 104),Z5740,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2881,(R Z6400 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z328 79),Z3848,Z7183,(R u79 Z328 79)⟩,⟨Z1200,(R Z5008 u76 76),Z1200,Z1200⟩,⟨Z2223,Z5991,Z2223,Z2223⟩,⟨(R u127 Z3062 127),(R Z6558 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4144,(R (R Z7399 u88 88) u92 92),(R u79 Z555 79)⟩,⟨Z1471,(R (R Z5195 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6126,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3219,Z6699,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z748 79),Z4466,(R (R Z7558 u88 88) u116 116),(R u79 Z748 79)⟩,⟨Z1810,(R (R Z5403 u22 22) u86 86),Z1810,Z1810⟩,⟨(R u113 Z2633 113),Z6256,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3373,Z6843,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3701,(R Z7094 u88 88),(R u36 Z159 36)⟩,⟨Z985,Z4891,(R Z7763 u116 116),Z985⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6452 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z372 40),Z3883,(R Z7230 u92 92),(R u40 Z372 40)⟩,⟨Z1277,(R Z5050 u76 76),Z1277,Z1277⟩,⟨(R u36 Z2260 36),Z6030,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3109,Z6588,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z632 15),Z4222,(R Z7465 u116 116),(R u15 Z632 15)⟩,⟨Z1529,Z5266,Z1529,Z1529⟩,⟨(R u49 Z2511 49),(R Z6160 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z6727,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4636,Z7604,(R u15 Z766 15)⟩,⟨(R u36 Z1828 36),Z5439,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2707 49),(R Z6296 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,Z6895,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,Z6970,(R u65 Z26 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4731,(R Z7650 u92 92),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1901 102),Z5604,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2787 102),Z6346,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z7125 u116 116),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R Z4934 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2168 106),Z5864,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2994 106),Z6494,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4040,Z7268,(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5085 u22 22) u86 86),Z1344,Z1344⟩,⟨Z2351,Z6071,Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z6655,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R (R Z4284 u22 22) u86 86),(R (R Z7511 u88 88) u92 92),Z691⟩,⟨Z1617,(R (R Z5326 u22 22) u86 86),Z1617,Z1617⟩,⟨(R u113 Z2540 113),Z6196,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z6770,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,Z7026,(R u1 Z45 1)⟩,⟨Z941,Z4781,(R Z7684 u92 92),Z941⟩,⟨(R (R u102 Z1972 102) u104 104),Z5699,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2847 127),(R Z6380 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3813,Z7161,(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),(R Z4962 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2184 106),Z5960,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 Z3025 63),Z6536,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4106 u76 76),(R (R Z7317 u88 88) u116 116),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1404,Z5168,Z1404,Z1404⟩,⟨(R u106 Z2387 106),Z6102,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3198,(R Z6679 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z722,Z4328,(R Z7530 u88 88),Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5365 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),Z6230,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3316,Z6809,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z113,Z3639,(R Z7056 u92 92),Z113⟩,⟨Z973,Z4836,(R Z7724 u116 116),Z973⟩,⟨Z2029,Z5747,Z2029,Z2029⟩,⟨(R (R Z2909 u88 88) u104 104),Z6410,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,Z7194,(R u79 Z340 79)⟩,⟨(R Z1208 u22 22),(R Z5030 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2237,Z5998,Z2237,Z2237⟩,⟨Z3075,Z6563,Z3075,Z3075⟩⟩,⟨⟨Z568,Z4172,(R Z7406 u88 88),Z568⟩,⟨Z1491,(R (R Z5202 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6132,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3223,(R Z6704 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z752 79),Z4496,(R Z7562 u88 88),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),(R (R Z5408 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2645 u116 116),Z6270,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3380,Z6859,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z179,Z3716,(R Z7107 u92 92),Z179⟩,⟨Z989,Z4899,(R Z7791 u116 116),Z989⟩,⟨(R Z2105 u42 42),Z5833,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2946 113),(R Z6458 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3922,(R (R Z7235 u92 92) u116 116),(R Z400 u88 88)⟩,⟨(R u90 Z1320 90),(R Z5054 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u106 Z2271 106),Z6038,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3121 u92 92) u116 116),Z6594,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4242,(R Z7486 u116 116),(R u79 Z646 79)⟩,⟨Z1536,Z5290,Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6167,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),(R Z6736 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4678,Z7629,(R u79 Z787 79)⟩,⟨(R u36 Z1832 36),Z5458,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2732 113),Z6310,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3462,Z6900,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,Z6913,(R u1 Z7 1)⟩,⟨(R Z810 u76 76),Z4694,(R Z7635 u92 92),(R Z810 u76 76)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5495,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u113 Z2745 113),Z6320,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3733,(R Z7113 u92 92),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4915 u76 76),Z7814,(R (R Z1019 u88 88) u116 116)⟩,⟨(R u106 Z2113 106),Z5853,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2958 113),(R Z6478 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3984,Z7246,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1331 90),Z5062,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2300,(R Z6046 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3126 63),Z6608,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4256 u22 22) u86 86),(R Z7499 u88 88),(R u79 Z658 79)⟩,⟨(R Z1550 u86 86),Z5308,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2529 113),Z6176,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),(R Z6750 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R Z6978 u92 92),(R u65 Z34 65)⟩,⟨(R u90 Z905 90),(R Z4740 u76 76),(R Z7673 u92 92),(R u90 Z905 90)⟩,⟨(R u102 Z1955 102),Z5629,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2801 u86 86),(R (R Z6356 u88 88) u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z247,Z3767,Z7136,Z247⟩,⟨Z1129,(R (R (R Z4941 u22 22) u76 76) u86 86),Z1129,Z1129⟩,⟨(R u106 Z2173 106),Z5870,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z3003 106),Z6514,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z455,(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7284 u116 116),Z455⟩,⟨Z1366,Z5101,Z1366,Z1366⟩,⟨(R (R Z2370 u38 38) u42 42),Z6083,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3182,(R Z6664 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z705,(R (R Z4300 u22 22) u86 86),(R Z7517 u88 88),Z705⟩,⟨Z1631,(R (R Z5347 u22 22) u86 86),Z1631,Z1631⟩,⟨(R u49 Z2545 49),Z6209,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),(R Z6795 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7035 u116 116),(R u65 Z66 65)⟩,⟨Z952,(R (R Z4788 u22 22) u86 86),(R Z7694 u116 116),Z952⟩,⟨Z1977,Z5727,Z1977,Z1977⟩,⟨Z2859,(R Z6388 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3828,Z7169,(R u15 Z308 15)⟩,⟨Z1187,(R Z4987 u76 76),Z1187,Z1187⟩,⟨Z2189,(R Z5974 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3045 127),Z6548,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4120 u76 76),(R Z7341 u92 92),(R u15 Z513 15)⟩,⟨(R Z1416 u26 26),Z5184,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6112,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3208,Z6686,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z741 15),Z4426,(R Z7541 u88 88),(R u15 Z741 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5371 u22 22) u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2597 49),Z6242,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R Z6824 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,Z7081,(R u65 Z126 65)⟩,⟨Z978,Z4877,(R Z7730 u116 116),Z978⟩,⟨(R u40 Z2039 40),Z5752,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2917 49),Z6430,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z353,Z3868,(R Z7205 u88 88),Z353⟩,⟨(R u90 Z1262 90),(R Z5035 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2247 36),Z6016,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3091,Z6570,Z3091,Z3091⟩⟩,⟨⟨Z585,(R (R Z4189 u22 22) u86 86),(R Z7430 u92 92),Z585⟩,⟨Z1499,Z5218,Z1499,Z1499⟩,⟨(R Z2501 u104 104),Z6148,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3228,Z6712,Z3228,Z3228⟩⟩,⟨⟨Z758,Z4542,(R Z7567 u92 92),Z758⟩,⟨(R u36 Z1821 36),(R (R Z5413 u22 22) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2666 36),Z6280,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3418,(R Z6878 u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z6945,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4708,(R (R Z7640 u92 92) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),Z5504,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2775 u22 22),Z6332,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3743,(R Z7117 u92 92),(R u1 Z200 1)⟩,⟨Z1023,(R Z4919 u76 76),(R Z7841 u116 116),Z1023⟩,⟨Z2125,Z5857,Z2125,Z2125⟩,⟨Z2976,(R (R Z6483 u92 92) u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3988 u22 22) u86 86),Z7255,(R u1 Z414 1)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5075 u22 22) u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2319,Z6060,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z6615,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R (R Z4264 u22 22) u86 86),(R (R Z7503 u88 88) u92 92),Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5315 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6184,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),Z6759,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,Z6987,(R u1 Z38 1)⟩,⟨Z923,Z4760,(R Z7677 u92 92),Z923⟩,⟨(R u102 Z1959 102),Z5648,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2824 63),(R Z6363 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3774,(R Z7142 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨Z1145,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1145,Z1145⟩,⟨(R u106 Z2177 106),Z5891,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6522 u116 116),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4076 u76 76),Z7292,(R Z480 u26 26)⟩,⟨(R Z1392 u92 92),Z5126,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6091 u116 116),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3188,Z6670,Z3188,Z3188⟩⟩,⟨⟨Z715,(R (R Z4304 u22 22) u86 86),(R Z7521 u88 88),Z715⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5351 u22 22) u86 86),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2549 49),Z6216,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),(R Z6800 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7044,(R u65 Z71 65)⟩,⟨Z965,(R (R Z4795 u22 22) u86 86),Z7703,Z965⟩,⟨Z1990,Z5731,Z1990,Z1990⟩,⟨Z2872,(R Z6396 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z317 15),Z3842,(R Z7174 u88 88),(R u15 Z317 15)⟩,⟨Z1191,(R Z5004 u76 76),Z1191,Z1191⟩,⟨Z2212,(R Z5982 u92 92),Z2212,Z2212⟩,⟨(R u127 Z3056 127),Z6554,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4132,(R Z7350 u116 116),(R u15 Z531 15)⟩,⟨Z1465,Z5191,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6122 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,(R Z6692 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z745 79),Z4452,(R (R Z7554 u88 88) u116 116),(R u79 Z745 79)⟩,⟨Z1783,(R (R Z5394 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2608 49),Z6250,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3327,(R Z6836 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R Z7090 u88 88),(R u65 Z130 65)⟩,⟨Z982,Z4881,Z7736,Z982⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5826,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u49 Z2927 49),Z6446,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3879,(R Z7214 u88 88),(R u40 Z366 40)⟩,⟨(R u90 Z1268 90),(R Z5045 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u36 Z2251 36),Z6022,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3095,Z6582,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z619 15),Z4194,Z7459,(R u15 Z619 15)⟩,⟨Z1510,Z5257,Z1510,Z1510⟩,⟨(R Z2505 u104 104),Z6153,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3237 63),(R Z6719 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4551,Z7583,(R u15 Z763 15)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R Z5417 u22 22) u86 86),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u49 Z2701 49),Z6290,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3437,(R Z6887 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z6954 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4718,(R Z7647 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,Z5596,Z1897,Z1897⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6340 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7122,(R u65 Z221 65)⟩,⟨Z1063,(R Z4926 u76 76),(R Z7852 u116 116),Z1063⟩,⟨(R u106 Z2165 106),Z5861,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6488 u92 92),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z4020,(R Z7262 u116 116),(R u65 Z437 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z5082 u22 22) u86 86),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2345,Z6066,Z2345,Z2345⟩,⟨(R u127 Z3154 127),Z6627,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,(R (R Z4271 u22 22) u86 86),(R (R Z7508 u88 88) u92 92),Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5323 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6190,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R Z6765 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3561,Z7015,(R u1 Z42 1)⟩,⟨Z937,Z4773,(R Z7681 u92 92),Z937⟩,⟨(R u102 Z1969 102),Z5661,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2840 127),(R Z6370 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3799,Z7151,(R u102 Z282 102)⟩,⟨Z1167,(R Z4953 u76 76),Z1167,Z1167⟩,⟨(R u106 Z2181 106),(R Z5943 u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6532,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4100 u76 76),(R Z7310 u88 88),(R (R Z485 u26 26) u42 42)⟩,⟨Z1401,Z5144,Z1401,Z1401⟩,⟨(R u102 Z2383 102),Z6098,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3195,Z6675,Z3195,Z3195⟩⟩,⟨⟨Z719,(R (R Z4312 u22 22) u86 86),(R Z7527 u88 88),Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5360 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6223 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3298 127),(R Z6804 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R Z7050 u116 116),(R u1 Z100 1)⟩,⟨Z970,Z4807,Z7718,Z970⟩,⟨(R Z2025 u104 104),Z5741,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6402 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3849,(R Z7185 u116 116),(R u79 Z331 79)⟩,⟨Z1201,(R Z5009 u76 76),Z1201,Z1201⟩,⟨Z2224,Z5992,Z2224,Z2224⟩,⟨(R u127 Z3063 127),(R Z6559 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4146,(R Z7400 u88 88),(R u79 Z556 79)⟩,⟨Z1478,(R (R Z5196 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6128,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,Z6700,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z749 79),Z4468,(R Z7559 u88 88),(R u79 Z749 79)⟩,⟨Z1811,(R (R Z5404 u22 22) u86 86),Z1811,Z1811⟩,⟨(R u113 Z2634 113),Z6260,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R Z6845 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3703,Z7103,(R u36 Z160 36)⟩,⟨Z986,Z4892,(R Z7766 u116 116),Z986⟩,⟨Z2095,Z5830,Z2095,Z2095⟩,⟨Z2935,(R Z6454 u92 92),Z2935,Z2935⟩⟩,⟨⟨Z374,Z3885,(R Z7232 u92 92),Z374⟩,⟨Z1280,(R Z5051 u76 76),Z1280,Z1280⟩,⟨Z2261,Z6032,Z2261,Z2261⟩,⟨(R Z3118 u116 116),(R Z6590 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z633 15),Z4224,Z7466,(R u15 Z633 15)⟩,⟨Z1530,Z5267,Z1530,Z1530⟩,⟨(R u49 Z2514 49),Z6162,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z6730,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4640,Z7611,(R u15 Z767 15)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5441,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u49 Z2719 49),Z6298,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,Z6896,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R Z6971 u92 92),(R u65 Z27 65)⟩,⟨(R Z887 u22 22),Z4732,(R Z7655 u92 92),(R Z887 u22 22)⟩,⟨(R u102 Z1905 102),Z5605,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2790,Z6348,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z7126,(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R Z4935 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2169 106),Z5865,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u90 Z2995 90),Z6495,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4048,(R Z7269 u116 116),(R u65 Z447 65)⟩,⟨Z1345,(R (R Z5086 u22 22) u86 86),Z1345,Z1345⟩,⟨Z2352,Z6078,Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6656,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R (R Z4292 u22 22) u86 86),(R Z7512 u88 88),Z693⟩,⟨Z1627,(R (R Z5340 u22 22) u86 86),Z1627,Z1627⟩,⟨Z2541,Z6198,Z2541,Z2541⟩,⟨(R u63 Z3270 63),Z6774,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,Z7027,(R u65 Z62 65)⟩,⟨Z948,Z4783,(R (R Z7685 u92 92) u116 116),Z948⟩,⟨(R (R u102 Z1973 102) u104 104),Z5701,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6382 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3814,Z7162,(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),(R Z4964 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2185 106),Z5962,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3030 63),Z6538,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4108 u76 76),Z7331,(R u90 Z502 90)⟩,⟨Z1411,Z5169,Z1411,Z1411⟩,⟨(R u102 Z2388 102),Z6104,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3199,(R Z6680 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z723,Z4340,(R Z7534 u88 88),Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5367 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),Z6232,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3317,Z6817,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7067,(R u65 Z115 65)⟩,⟨Z974,Z4851,Z7725,Z974⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5748,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6412,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,Z7196,(R u79 Z341 79)⟩,⟨Z1235,(R Z5031 u76 76),Z1235,Z1235⟩,⟨Z2238,Z6000,Z2238,Z2238⟩,⟨Z3084,Z6564,Z3084,Z3084⟩⟩,⟨⟨Z577,Z4176,(R (R Z7408 u88 88) u116 116),Z577⟩,⟨Z1494,(R (R Z5204 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2454,Z6136,Z2454,Z2454⟩,⟨Z3224,(R Z6707 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z753 79),Z4508,(R Z7563 u88 88),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R (R Z5409 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2652,Z6272,Z2652,Z2652⟩,⟨Z3397,(R Z6860 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3718,(R Z7108 u92 92),(R Z188 u76 76)⟩,⟨Z990,Z4901,Z7804,Z990⟩,⟨(R Z2107 u42 42),Z5834,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2947 113),(R Z6460 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3958,(R Z7236 u92 92),(R Z401 u104 104)⟩,⟨(R u90 Z1321 90),(R Z5055 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2274,Z6040,Z2274,Z2274⟩,⟨(R (R Z3122 u92 92) u116 116),Z6596,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z647 79),Z4246,(R (R Z7489 u88 88) u92 92),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),Z5299,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2525 113),Z6168,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),Z6737,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4680,(R Z7630 u116 116),(R u79 Z788 79)⟩,⟨(R u36 Z1833 36),Z5460,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2733 113),Z6312,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3463,(R Z6903 u88 88),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34630 ok34630)
