import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 127550328799280) (lf 57349)) (node (lf 1826967) (lf 8855419023669752184856) (lf 1826967) (lf 1826967)) (node (lf 129207314768011) (lf 909808494965243924) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 747672308155727880) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268844169) (lf 3309923) (lf 8560172059089269456956) (lf 10268844169)) (node (lf 59926403964941) (lf 864793387331960876) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241853461) (lf 12819300400) (lf 6241853461) (lf 6241853461)) (node (lf 991349) (lf 828755799320117260) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 1080977167783411747) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 9150593969139103825978) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 1004413780195098684) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 1044936278552674324) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161560200) (lf 1080969473349779520) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96718788228421268288176160) (lf 972852292678778888) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564549) (lf 115455096930384) (lf 7852564549) (lf 7852564549)) (node (lf 8657969249) (lf 846770192460939306) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 873778601320824964) (lf 3522881) (lf 972878686527881266) (lf 873778601320824964)) (node (lf 12953329817) (lf 1116978477548273692) (lf 12953329817) (lf 12953329817)) (node (lf 1062970471896088716) (lf 1098983322371915796) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135039063399416036) (lf 828760197098258440) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3252619) (lf 9003056046445689634876) (lf 11476885643)) (node (lf 1071961176664260750) (lf 1135020364117164076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 127556167467056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 101164465651724) (lf 16712130775) (lf 16712130775))) (node (node (lf 237589) (lf 1134990678645768216) (lf 237589) (lf 237589)) (node (lf 138001394393259) (lf 8265123242996786741326) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 122608700489796) (lf 15101304989) (lf 15101304989)) (node (lf 139105067180221) (lf 9002893894868871446548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537050976269) (lf 1117012564019970138) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 860278797688422412) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 990907373118521426) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 8560136020396645777450) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1098981675520393276) (lf 13221666949)) (node (lf 15503581351) (lf 8265006121918684200988) (lf 15503581351) (lf 15503581351)) (node (lf 8781650092016033906830) (lf 1044957720237375526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 7969840191345168711688) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279629) (lf 3383707) (lf 9003002007648207601732) (lf 10537279629)) (node (lf 133603213598867) (lf 9297978763947629002798) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973401625) (lf 1004418177570586674) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554793) (lf 8707908114877520871436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282175639) (lf 113259361976364) (lf 12282175639) (lf 12282175639)) (node (lf 33539064438813) (lf 9150666042126304673878) (lf 33539064438813) (lf 33539064438813)) (node (lf 106389051217826615441096736) (lf 1099000917779185732) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9335178535360133824700) (lf 8707908119275567382548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719763613) (lf 9297861658262689251352) (lf 121508719763613) (lf 121508719763613)) (node (lf 14430036103) (lf 909804096918732812) (lf 14430036103) (lf 14430036103)) (node (lf 1621361844068098150) (lf 1044956072647655516) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375385) (lf 111063023042608) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 1062964973129269330) (lf 13356032135)) (node (lf 32438747504683) (lf 819750793317302316) (lf 32438747504683) (lf 32438747504683)) (node (lf 981902380672499858) (lf 909832139498405930) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679251) (lf 9003056017858387312648) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 131951059927107) (lf 8707908153360427843666) (lf 7600842263877932630150)) (node (lf 11437512784544503578662) (lf 9298276001523035996206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711884953) (lf 108864470450246) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 81369229557780) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101715094462613) (lf 1135002773273673774) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565801365660) (lf 105012487651336) (lf 105565801365660) (lf 105565801365660)) (node (lf 106994141370981130044981282) (lf 1099000917913403462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 7231970444888118886438) (lf 2056415) (lf 2056415))) (node (node (lf 516123) (lf 8264979098121896673304) (lf 516123) (lf 516123)) (node (lf 1044953874094915720) (lf 860278798225293332) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2040041) (lf 6272523563778688778248) (lf 2040041) (lf 2040041)) (node (lf 3162411) (lf 1062952873400696880) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548869) (lf 3506487) (lf 1098993765584617520) (lf 548869)) (node (lf 1318945) (lf 9298167903037351002136) (lf 1318945) (lf 1318945)) (node (lf 13624713357) (lf 945837291984273428) (lf 13624713357) (lf 13624713357)) (node (lf 110016824881924623630630956) (lf 6936741458422261956616) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1138699) (lf 3309929) (lf 8560199080687033729084) (lf 1138699)) (node (lf 59927477723149) (lf 1116994970222805036) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852499013) (lf 107764957872176) (lf 7852499013) (lf 7852499013)) (node (lf 1135043461982863588) (lf 8707628891700623392780) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 702645114417414168) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184537) (lf 8043744292016778559552) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718605853) (lf 1004423675799896124) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 7453331363877431509012) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 981897978128842830) (lf 6107389979) (lf 6107389979)) (node (lf 869299194305118368) (lf 1004423672310235144) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908965) (lf 120952655151184) (lf 1908965) (lf 1908965)) (node (lf 17249050865) (lf 1062942977795948586) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 846774591849726002) (lf 4630585349)) (node (lf 15101075617) (lf 7084333436405832597532) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929465414) (lf 122606686961702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960495) (lf 891813890416492552) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 3449251) (lf 1044942872669454404) (lf 1155085)) (node (lf 62125695688749) (lf 1008926169741606956) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415303) (lf 129749620613168) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 1062950676525318156) (lf 16577781975) (lf 16577781975))) (node (node (lf 702645114753925252) (lf 837755302262030364) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150620029098) (lf 9150593980134220103758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 972885278027612228) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 1044916484390387732) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127537679366701088780) (lf 1135030261064368224) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613957) (lf 105012756086796) (lf 1613957) (lf 1613957)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 1062942977796210730) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 990899682509815876) (lf 1543577607)) (node (lf 1515687) (lf 7896134290838605381660) (lf 1515687) (lf 1515687)) (node (lf 184725470322766) (lf 1098969576328912934) (lf 184725470322766) (lf 184725470322766)) (node (lf 62129454063665) (lf 9002857859474782650376) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301723147) (lf 3539327) (lf 9003074066341757288518) (lf 5301723147)) (node (lf 133053390676114) (lf 7600923345159537033262) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120967257) (lf 1044932977064927282) (lf 8120967257) (lf 8120967257)) (node (lf 136905775325369) (lf 6936723450620822208532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159239) (lf 131951059927084) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 9298239996915272777818) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 945864779774967878) (lf 141302345474265) (lf 141302345474265)) (node (lf 1056863) (lf 8707628905994274553894) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 864774695634173976) (lf 121508719730829) (lf 121508719730829)) (node (lf 15637995717) (lf 1004418175020449804) (lf 15637995717) (lf 15637995717)) (node (lf 16712016103) (lf 1062972122370768988) (lf 16712016103) (lf 16712016103)) (node (lf 3375389) (lf 120958627840048) (lf 3375389) (lf 3375389)))) (node (node (node (lf 145136138895364) (lf 3490139) (lf 1062968271664152664) (lf 145136138895364)) (node (lf 102816082649227) (lf 1008901980485435436) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241853523) (lf 972870984376451114) (lf 6241853523) (lf 6241853523)) (node (lf 16846332147) (lf 828743704692031500) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 136352529252472) (lf 9003056061838852423768) (lf 720655664502898824)) (node (lf 135802102669491) (lf 8855446061760190873654) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 122610043519064) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 1044916484390125588) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 1008906381753581622) (lf 101715631349909) (lf 101715631349909)) (node (lf 138551351550108) (lf 122607895642120) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876163) (lf 972888576562495562) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 8560136018197622521894) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 9150449835259330035736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 1004400583371014164) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 7231754255613330292744) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 972885277557686320) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1098997064119550000) (lf 1138821)) (node (lf 4362346521) (lf 819740897712635932) (lf 4362346521) (lf 4362346521)) (node (lf 15906611397) (lf 990873288258060308) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314358828) (lf 846751500763267080) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5033271307) (lf 3244397) (lf 7969939299124273365052) (lf 5033271307)) (node (lf 26941189349415) (lf 981890277923356716) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308438262711205908) (lf 111063492804656) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 138554908754148) (lf 972854491231944716) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1220629) (lf 837753103238774808) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 9150593972437638709312) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 1062972120223285308) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 8707709960891962720276) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 1135020365459718222) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 1062954524547579912) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 127558314950736) (lf 16443547845) (lf 16443547845)) (node (lf 17249018081) (lf 882806693443436586) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9003056040948131495986) (lf 9463472261)) (node (lf 417827) (lf 9297942725255005323292) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 846767993639108646) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 972878683709308936) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206988891270258698) (lf 3219847) (lf 8117513256112264724548) (lf 1206988891270258698)) (node (lf 1369155862660497452) (lf 1117015860944044076) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076798002144061571270) (lf 134155384815664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 8560136003903971360780) (lf 2039929) (lf 2039929))) (node (node (lf 85772108734596) (lf 1008892088102420508) (lf 85772108734596) (lf 85772108734596)) (node (lf 1548349) (lf 9298276019115222040654) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1044942878508122180) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 8117513229723985657876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 702645107706527768) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511682) (lf 1004406080392364044) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 1099000918718709842) (lf 15503777959) (lf 15503777959)) (node (lf 3227913) (lf 882803388063301680) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3342673) (lf 1098987173078532166) (lf 9597689991)) (node (lf 15637880999) (lf 9150512887853136592924) (lf 15637880999) (lf 15637880999)) (node (lf 7718264915) (lf 860285396771553322) (lf 7718264915) (lf 7718264915)) (node (lf 1153054011731837160) (lf 9002893888271801679880) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 13087408172) (lf 1098997064119550032) (lf 9731956871)) (node (lf 7852154901) (lf 9150449847353957941294) (lf 7852154901) (lf 7852154901)) (node (lf 15101272279) (lf 1098976173398679602) (lf 15101272279) (lf 15101272279)) (node (lf 136905641238745) (lf 9002758786880050085908) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1253401) (lf 837765197866680366) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 122605479125012) (lf 4094009373) (lf 4094009373)) (node (lf 9445746397716005191840) (lf 990900776048754758) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 115457138689183988937637950) (lf 972868784883105830) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939724) (lf 1008889885857513496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15637995657) (lf 1044940126306500620) (lf 15637995657) (lf 15637995657)) (node (lf 16175145189) (lf 1062977062656868447) (lf 16175145189) (lf 16175145189)) (node (lf 3522845) (lf 882808885621522480) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907719) (lf 3440993) (lf 1098999267706437724) (lf 9731907719)) (node (lf 128654538793098) (lf 864791188308672556) (lf 128654538793098) (lf 128654538793098)) (node (lf 6241804357) (lf 1044940128319766570) (lf 6241804357) (lf 6241804357)) (node (lf 16577880243) (lf 8707529812508821061644) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662154376) (lf 107215269134380) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651925158) (lf 8043645209526441345082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 127558315606120) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 846777894948012052) (lf 16980599003) (lf 16980599003))) (node (node (lf 119309428007061) (lf 864793392700719162) (lf 119309428007061) (lf 119309428007061)) (node (lf 516143) (lf 1004410478170505224) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1044946177043005514) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 7748515307749944885286) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 8265069170114444247064) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 122607895740436) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040960235) (lf 9002641686692668473352) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 1098986069003108400) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1099005860212703280) (lf 1204359)) (node (lf 10805813393) (lf 963856087935975452) (lf 10805813393) (lf 10805813393)) (node (lf 129757137682628) (lf 1044957719029415956) (lf 129757137682628) (lf 129757137682628)) (node (lf 139104396091621) (lf 972852292208689160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3457393) (lf 9002983988851651575868) (lf 11476770955)) (node (lf 131403384971407) (lf 1135012667535654956) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834326425623) (lf 115461539381296) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 1098955282677366796) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946361877) (lf 981868291314892824) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550600218) (lf 8265105228598277226574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 1004411581708681284) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 7969876226739257507860) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 1117010364996714582) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 1099000913752653832) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 134148203995216) (lf 7986815079) (lf 7986815079)) (node (lf 17248821441) (lf 1062950678538584106) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 972880885953790012) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 8264979100320919928860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998051014) (lf 1004418176765280294) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 1098979473275912200) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940491) (lf 3441021) (lf 8117540277710028996676) (lf 9731940491)) (node (lf 3959873587) (lf 1135043453861691436) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 1004406082942500914) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515480) (lf 8560172032700990390284) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3691175955) (lf 95667175669804) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311931) (lf 9298140915524447191126) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 1062957271447494724) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 8707836061681529323540) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 8043483061248158040088) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430101703) (lf 891817738975625228) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642341) (lf 1044957723592818776) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195149) (lf 1098976173398310960) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 129754720993360) (lf 11208351879)) (node (lf 1908873) (lf 9298140883638609985564) (lf 1908873) (lf 1908873)) (node (lf 120410953375891) (lf 882810541734133802) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541480) (lf 8117513223126915891208) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706443) (lf 107215269789760) (lf 8707836095766389784658) (lf 13892706443)) (node (lf 1387172460931465236) (lf 8855446057362144362542) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 136903762043033) (lf 103366441820220) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956054201) (lf 9002776801278559600660) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330573011789929414664) (lf 981880385942798382) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115557187741) (lf 630578720997998600) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 1062958376529264710) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 1098969576328527910) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 7084333434206809341976) (lf 270359) (lf 270359)) (node (lf 15638143113) (lf 1062926485121916940) (lf 15638143113) (lf 15638143113)) (node (lf 1908965) (lf 1099008064269221996) (lf 1908965) (lf 1908965)) (node (lf 3211559) (lf 945859281344233520) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9731907717) (lf 3539297) (lf 882808886426894396) (lf 9731907717)) (node (lf 26941055131661) (lf 1008906378532012076) (lf 26941055131661) (lf 26941055131661)) (node (lf 5570600981) (lf 1098983323848310826) (lf 5570600981) (lf 5570600981)) (node (lf 9224480056519836713138) (lf 6936723446222775697420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 138551552344108) (lf 5570256915) (lf 5570256915)) (node (lf 12953526455) (lf 9298023806540972556346) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 134152767570015) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 101165002522644) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969714099905612644488) (lf 927847086018904128) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564847) (lf 909801897895477256) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 1062960569982378058) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 9002956955159259398182) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 8265105198911463276568) (lf 1564827) (lf 1564827)) (node (lf 13893197963) (lf 882786897200971796) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 7231790284410349322248) (lf 16040943819) (lf 16040943819)) (node (lf 3375413) (lf 1098989367538040880) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 134148203872304) (lf 90117)) (node (lf 1564815) (lf 9298140881439586730008) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 1004413777510744084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 6936723444023752441864) (lf 1941613) (lf 1941613))) (node (node (lf 10268844169) (lf 3178857) (lf 8707746011679214305340) (lf 10268844169)) (node (lf 33538393350157) (lf 981886979388424236) (lf 33538393350157) (lf 33538393350157)) (node (lf 7852466245) (lf 14966784048) (lf 7852466245) (lf 7852466245)) (node (lf 1024117) (lf 6936741460621285212172) (lf 1024117) (lf 1024117))) (node (node (lf 14161191059) (lf 1008923977362178134) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 9298167921729048674362) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555816989) (lf 103360469008444) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 1062950677062189076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 1116998270368809024) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705503264) (lf 1004421473286946824) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15906709733) (lf 122609640030288) (lf 15906709733) (lf 15906709733)) (node (lf 8657969217) (lf 882798990016774186) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1044936280565940274) (lf 1089541)) (node (lf 15100813465) (lf 1134992876326191132) (lf 15100813465) (lf 15100813465)) (node (lf 129757137633420) (lf 1098959680724262932) (lf 129757137633420) (lf 129757137633420)) (node (lf 1957999) (lf 9002812823478508863496) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3375481) (lf 9003074060844199149628) (lf 13624369291)) (node (lf 1071961176664227982) (lf 1008923970718318636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 127550328922160) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 972878683977744396) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657363) (lf 85771571003420) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109995) (lf 9150566958536455831630) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 945863686705791044) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 9002920916466635718676) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237020685) (lf 1135026962529484890) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 1004393985764278284) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1004423677276291154) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 882798990822244394) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1613957) (lf 3440975) (lf 107764488208452) (lf 1613957)) (node (lf 12282290311) (lf 8855301932278463594524) (lf 12282290311) (lf 12282290311)) (node (lf 62128917192783) (lf 1062954526560845862) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 8117414143935113560072) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246853) (lf 3408255) (lf 8707908145663846449220) (lf 10537246853)) (node (lf 102266796662930) (lf 8264979110216524578862) (lf 102266796662930) (lf 102266796662930)) (node (lf 66526963769431) (lf 1004421476105519154) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554777) (lf 9003056020057410568204) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429659287) (lf 117657408553004) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 8855446081551400173658) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 909835989198389318) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872510601273245884) (lf 9003056024455457079316) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 783709901133545496) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 105012756348940) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098148) (lf 1044956066809110620) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408153) (lf 12348686384) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 1098993770148298834) (lf 7305658333200028598407)) (node (lf 90067113590792198824411146) (lf 837765192095219756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1089988771729391762) (lf 105014769614890) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679219) (lf 9003074032256896827400) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 131954482741360) (lf 9003056058540317540434) (lf 79724190736521)) (node (lf 11437512784544503578646) (lf 8265006136212335362102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454570648) (lf 122608835559494) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9445854497302006923448) (lf 945837291111579668) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119307280507029) (lf 864791193677463606) (lf 119307280507029) (lf 119307280507029)) (node (lf 138551351550138) (lf 860285394489851912) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892581) (lf 111057050402890) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 7305757421183091310630) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 7896071238244798824472) (lf 778267) (lf 778267)) (node (lf 127557845958792) (lf 1004393986301149204) (lf 127557845958792) (lf 127557845958792)) (node (lf 1925227) (lf 630578717843881992) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 1098981670956531760) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 90119) (lf 3522871) (lf 990910671452045360) (lf 90119)) (node (lf 2214830105) (lf 9150666008041444212760) (lf 2214830105) (lf 2214830105)) (node (lf 15906611403) (lf 1004418175557320724) (lf 15906611403) (lf 15906611403)) (node (lf 13429734148749317144620) (lf 8707628889501600137224) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1006739467) (lf 3342697) (lf 1044938474622943292) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1135009369000722476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6241689621) (lf 107758515421232) (lf 6241689621) (lf 6241689621)) (node (lf 1135043461982863588) (lf 101164465389580) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 83572547747864) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 8265105220901695832128) (lf 16711622809) (lf 16711622809)) (node (lf 8389402717) (lf 1044940129527726140) (lf 8389402717) (lf 8389402717)) (node (lf 68726792364093) (lf 846758099175309332) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 1008919575893114958) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151800) (lf 1044940126038065160) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 122610311200848) (lf 16443613413) (lf 16443613413)) (node (lf 17249050849) (lf 1098971775351783466) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 9002893911361545863218) (lf 1409392645)) (node (lf 8265006124671490523280) (lf 8264925057125391384604) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 100949364644900102929465358) (lf 860285396503117862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 909828288926007304) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997285959254020) (lf 3506553) (lf 1062957271447371844) (lf 9887652997285959254020)) (node (lf 62126769446959) (lf 1080983764853276716) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441649815) (lf 129757338239024) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 1098979473544347660) (lf 16577781943) (lf 16577781943))) (node (node (lf 85772108734610) (lf 864776900026302492) (lf 85772108734610) (lf 85772108734610)) (node (lf 9224227824150620029082) (lf 9298167932724164952142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 1004421477313478724) (lf 794719) (lf 794719)) (node (lf 141304224653533) (lf 1062930883168305172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280084) (lf 1117024658647875696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 122604942131212) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1062972121699680338) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8707908131370195288106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 1062957276547874884) (lf 2617319431)) (node (lf 1368201) (lf 8043708243428550230044) (lf 1368201) (lf 1368201)) (node (lf 184725470445649) (lf 1099000915765919782) (lf 184725470445649) (lf 184725470445649)) (node (lf 111225898279995991999184976) (lf 7748515291257270468616) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723143) (lf 107212585435160) (lf 990907372917112912) (lf 5301723143)) (node (lf 1089973376620322962) (lf 7896071250339426730030) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510288921) (lf 1044957721042681906) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283625) (lf 7231871355800711905300) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 136349106503724) (lf 14429642887) (lf 14429642887)) (node (lf 35738221912093) (lf 9150666047623862812768) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890961569) (lf 1004418178912763974) (lf 123709890961569) (lf 123709890961569)) (node (lf 1007735) (lf 101166210220070) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 927825091356885016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277897) (lf 972854491702034444) (lf 13356277897) (lf 13356277897)) (node (lf 16712016103) (lf 1098999263142862940) (lf 16712016103) (lf 16712016103)) (node (lf 3391773) (lf 127555697705008) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188963496369373188) (lf 3318163) (lf 1098997068683182168) (lf 1188963496369373188)) (node (lf 129205167055019) (lf 1116988373152940076) (lf 129205167055019) (lf 129205167055019)) (node (lf 5973368901) (lf 990896932791222314) (lf 5973368901) (lf 5973368901)) (node (lf 16443662547) (lf 6936642381429482881036) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 107212584615960) (lf 9003074076237361938520) (lf 79724123619464)) (node (lf 101717107859607) (lf 9150593966940080570422) (lf 101717107859607) (lf 101717107859607)) (node (lf 104575551798932480008470554) (lf 120959098355804) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 1062930883168043028) (lf 8255135803) (lf 8255135803))) (node (node (lf 119307817394325) (lf 1080963975791640630) (lf 119307817394325) (lf 119307817394325)) (node (lf 532543) (lf 860290892048072712) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1004421477716131914) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 8707709970787567370278) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 9298023787849274884120) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 101165002383380) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 630578719991365640) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 990899676335603760) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1062970465587003440) (lf 1204357)) (node (lf 6509830169) (lf 837755296490553372) (lf 6509830169) (lf 6509830169)) (node (lf 14832672909) (lf 1004423673115541524) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091627) (lf 882780298319101960) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3309933) (lf 8117513251714218213436) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 1008911876090232876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 122609103093808) (lf 1761367) (lf 1761367)) (node (lf 138555110105316) (lf 990868890009862156) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1677893651) (lf 864774701003046936) (lf 1677893651) (lf 1677893651)) (node (lf 94902964506261946789871642) (lf 9298167925027583557696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305051) (lf 1099000917242314812) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672121417788) (lf 9002857866071852417044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 981902376175353942) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 1062972116733624328) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 129755190755408) (lf 2007269) (lf 2007269)) (node (lf 17249018049) (lf 101166478917674) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 9003074055346641010738) (lf 10000343173)) (node (lf 1876101) (lf 8855256896282189807644) (lf 1876101) (lf 1876101)) (node (lf 113813078204559) (lf 860290894061338662) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 990893082218823688) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 8560235113882099269700) (lf 9887652997285959254020)) (node (lf 1369155863667154990) (lf 1135030259721961516) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8191327264458147414166) (lf 105015709941810) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 8707709956493916209164) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237015) (lf 1080949682140479516) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 8265123247394833252438) (lf 4362575931) (lf 4362575931)) (node (lf 1843423) (lf 1044942872669577284) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 8707809040083765051412) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186389) (lf 7084252369413516525592) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027664488512300269574) (lf 882810539720867852) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 990910671653404760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 97861903990832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 972888582535184458) (lf 10134560903)) (node (lf 15637733513) (lf 8043744272225569259548) (lf 15637733513) (lf 15637733513)) (node (lf 63228026183699) (lf 122607895920682) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153054011731837160) (lf 1044909887320621064) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745239183) (lf 107214598701110) (lf 1099005860212703312) (lf 11745239183)) (node (lf 7852236821) (lf 9298023799943902789678) (lf 7852236821) (lf 7852236821)) (node (lf 136904298930391) (lf 1099000916571226162) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238713) (lf 765693303735009300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13745439023113) (lf 864786795630952494) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 105013293342740) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564941984) (lf 1004423676470984774) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 990883183661023270) (lf 2105595) (lf 2105595))) (node (node (lf 8117414155484147122316) (lf 1080947480969183256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638143173) (lf 1044912086343999500) (lf 15638143173) (lf 15638143173)) (node (lf 16175145189) (lf 1062977070374420584) (lf 16175145189) (lf 16175145189)) (node (lf 3359007) (lf 891816085010481200) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907719) (lf 3473761) (lf 1062977067757174888) (lf 9731907719)) (node (lf 128655344099466) (lf 927841584031383596) (lf 128655344099466) (lf 128655344099466)) (node (lf 7852499027) (lf 1044957720505810986) (lf 7852499027) (lf 7852499027)) (node (lf 16846315731) (lf 9002677717688710758412) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 113262784528428) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8265006138411358617658) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 129755191378028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 882806691967041556) (lf 16980598971) (lf 16980598971))) (node (node (lf 119309428072601) (lf 1008908580776837178) (lf 119309428072601) (lf 119309428072601)) (node (lf 1581247) (lf 891817738707189768) (lf 1581247) (lf 1581247)) (node (lf 1089999768121016514) (lf 1044946171204460618) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658067577) (lf 9002893904764476096550) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 8855364980474223640600) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 846758100181942292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 666607514862911496) (lf 16846266603) (lf 16846266603)) (node (lf 3244337) (lf 990900775847247920) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1099008059235991600) (lf 1204363)) (node (lf 12953329821) (lf 981870486713892892) (lf 12953329821) (lf 12953329821)) (node (lf 120959836651660) (lf 1062930883168165908) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175177957) (lf 1044909887320358920) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 3482023) (lf 8560280145480326545468) (lf 13624254603)) (node (lf 131403384938639) (lf 963883575726948396) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 122609640030256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 828760197366693900) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893637) (lf 1008889889079164952) (lf 1677893637) (lf 1677893637)) (node (lf 103916399648939) (lf 8855401038958056620110) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 909834883244310596) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 8117450179329202356244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 1135024763506229334) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 860268902083624972) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 134155384815696) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 1098979475557613610) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1155205) (lf 3195211) (lf 990895284463304764) (lf 1155205)) (node (lf 10847144912192639614982) (lf 8855274910680699322396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 999912930287337614) (lf 1004421475300212774) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 7231970428395444469768) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537246859) (lf 3506557) (lf 8707836088069808390212) (lf 10537246859)) (node (lf 102816619585683) (lf 8043600166933097791534) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 882810542271004722) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 8707745985290935238668) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5838921751) (lf 100065222246444) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 8855446079352376918102) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 1062972120760156228) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 9002983966861419020308) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638229) (lf 8264843990133075312664) (lf 103914654638229) (lf 103914654638229)) (node (lf 15503843527) (lf 891789698409218060) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044900) (lf 1062968266563772504) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244301) (lf 103366441533488) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 134152767570000) (lf 13355835527)) (node (lf 15637880969) (lf 8855446047466539712540) (lf 15637880969) (lf 15637880969)) (node (lf 133605092909203) (lf 882798991828877354) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663525096) (lf 9002956938666584981512) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745222791) (lf 113262785069134) (lf 9002984000946279481426) (lf 11745222791)) (node (lf 169332575715348) (lf 9150593962542034059310) (lf 169332575715348) (lf 169332575715348)) (node (lf 16711950553) (lf 122608164470844) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360920) (lf 101165002260500) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573015638421454856) (lf 1008901983707070510) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 139101174472891) (lf 860268901815189512) (lf 139101174472891) (lf 139101174472891)) (node (lf 827459) (lf 1062958370959122502) (lf 827459) (lf 827459)) (node (lf 2105535) (lf 846777896155971622) (lf 2105535) (lf 2105535))) (node (node (lf 270351) (lf 7895990173451506008088) (lf 270351) (lf 270351)) (node (lf 127557845958852) (lf 1062972117002059788) (lf 127557845958852) (lf 127557845958852)) (node (lf 16712081641) (lf 1099008059235991647) (lf 16712081641) (lf 16712081641)) (node (lf 3227943) (lf 972880879511109680) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268778629) (lf 3162467) (lf 7748515319844572790844) (lf 10268778629)) (node (lf 59926672416811) (lf 1080963973643681836) (lf 59926672416811) (lf 59926672416811)) (node (lf 7852417045) (lf 1098971775352168490) (lf 7852417045) (lf 7852417045)) (node (lf 2007157) (lf 8707610877302113878028) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 878307492130979886) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719513) (lf 8043744288718243676218) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956382669815962) (lf 134155385372788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 945857086750343188) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576596) (lf 963875883037933632) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581121) (lf 105012487913480) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1062972121162809418) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 8707908129171172032550) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 8855401009271242670104) (lf 1826971) (lf 1826971)) (node (lf 15772377291) (lf 1004410478975811604) (lf 15772377291) (lf 15772377291)) (node (lf 16040943787) (lf 7748299118475156291592) (lf 16040943787) (lf 16040943787)) (node (lf 3391797) (lf 115454224498736) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 972892974139195440) (lf 155653)) (node (lf 1826959) (lf 8855446045267516456984) (lf 1826959) (lf 1826959)) (node (lf 14832722117) (lf 81370236452884) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930605) (lf 9002758780282980319240) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187977) (lf 3211625) (lf 9002893916859104002108) (lf 1187977)) (node (lf 59927477755949) (lf 1008908577555300396) (lf 59927477755949) (lf 59927477755949)) (node (lf 5973254165) (lf 105015977410608) (lf 5973254165) (lf 5973254165)) (node (lf 139104933028083) (lf 7231889365801174908940) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 1080987068958376032) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 7896134310629814681664) (lf 12953526425) (lf 12953526425)) (node (lf 8389369947) (lf 1004418178241675324) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366109) (lf 1098979474081218580) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 1135012668878323776) (lf 3959660571) (lf 3959660571)) (node (lf 106115557171361) (lf 990896930509520904) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443580645) (lf 118753631862864) (lf 16443580645) (lf 16443580645)) (node (lf 8657838145) (lf 990885382684278826) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3178821) (lf 1062950679075455026) (lf 872488965)) (node (lf 12953329809) (lf 6715398554930970476572) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 1099000914557960212) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 846777894142705672) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3408249) (lf 972885277557784644) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1080981565829988396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415315) (lf 127558314950704) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 990893082487259148) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 783712106733486108) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109979) (lf 9298140911126400680014) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353181) (lf 945863680263340100) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 972858889278717972) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 1080987065535823968) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459221259480481796) (lf 860280996711710732) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257863) (lf 1044950569250971730) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 8707746001783609655338) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3457359) (lf 945863686236028996) (lf 1105927)) (node (lf 15503646887) (lf 9150449837458353291292) (lf 15503646887) (lf 15503646887)) (node (lf 1513271053890756686) (lf 1062972118746890278) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186161) (lf 8560136001704948105224) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 702640716170477700) (lf 3441023) (lf 9003056050843736145988) (lf 702640716170477700)) (node (lf 133053390700723) (lf 9150422825756193669166) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332287348761) (lf 1004423675128807474) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554745) (lf 747678905225494548) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159251) (lf 119856431841324) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 9150593986731289870426) (lf 4362575917) (lf 4362575917)) (node (lf 106390194929471084095471648) (lf 909835982755938374) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056891) (lf 9003074038853966594068) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 819738698689380376) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 76972189941772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 1044957723861254236) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424537) (lf 115461069619248) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3359067) (lf 990910677626093656) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 864786790262095916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970752647314) (lf 93464864358442) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 6124985642184786214924) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 136349106503715) (lf 9003002018643323879512) (lf 88520417976457)) (node (lf 11437512784544503480342) (lf 8265105215404137693238) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 122609640865874) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 972858889278455828) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119309428007063) (lf 927841588460765238) (lf 119309428007063) (lf 119309428007063)) (node (lf 1135012671898730652) (lf 1004400582565707784) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 945866978798223434) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 846767994779959334) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 8265006119719660945432) (lf 188431) (lf 188431)) (node (lf 127557845942408) (lf 1004396185324437524) (lf 127557845942408) (lf 127557845942408)) (node (lf 7449976939) (lf 828739306377019400) (lf 7449976939) (lf 7449976939)) (node (lf 3375405) (lf 107757508788272) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 1044953867785797680) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 9298239960631389061144) (lf 4362346525) (lf 4362346525)) (node (lf 14832722061) (lf 972858889748545556) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314407980) (lf 801715503818473480) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1812045835) (lf 3178861) (lf 1062952873400860732) (lf 1812045835)) (node (lf 11068532865973856059404) (lf 927847081589604396) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7852498965) (lf 122608700391472) (lf 7852498965) (lf 7852498965)) (node (lf 138555110105330) (lf 846753699786522636) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161436819) (lf 783709907710230552) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780440) (lf 8855401031261475225664) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321693) (lf 1044957721713770556) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 8117414150532183326740) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 1080977169931173966) (lf 10537361547) (lf 10537361547)) (node (lf 9445602264933595545760) (lf 1044909887320743944) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676933) (lf 127556167467088) (lf 15906676933) (lf 15906676933)) (node (lf 17249050817) (lf 6936777505910978658346) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 1098976173398556722) (lf 4630618117)) (node (lf 319523) (lf 8855220867485170778140) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 105015709843494) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 101164197216264) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206980094170578948) (lf 3539321) (lf 1098986069003206724) (lf 1206980094170578948)) (node (lf 62126769446957) (lf 1135026961187029036) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116164807) (lf 134153237332016) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 7231970430594467725324) (lf 16577650871) (lf 16577650871))) (node (node (lf 83572884127876) (lf 927827294809604124) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227824150619963546) (lf 9150666037728258162766) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (node (lf 141304224653501) (lf 1098959680724140052) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280076) (lf 1135039057157390448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687948871) (lf 105015709630476) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 1098993770618060882) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 101167015542832) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 1098986073566904388) (lf 4764803079)) (node (lf 1908903) (lf 8265069172313467502620) (lf 1908903) (lf 1908903)) (node (lf 1728595) (lf 105014769352746) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 8117450172732132589576) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5301985295) (lf 107212853870620) (lf 1044953867785797712) (lf 5301985295)) (node (lf 4094058517) (lf 8043645202929371578414) (lf 4094058517) (lf 4094058517)) (node (lf 8120901657) (lf 1062947375842844722) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283609) (lf 7748380189865518874644) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429905047) (lf 138548129792044) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311917) (lf 9298240000213807661152) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564942040) (lf 972886377539240006) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1007711) (lf 846767993437683750) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 963853888912719896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638143175) (lf 990868890211549196) (lf 15638143175) (lf 15638143175)) (node (lf 1908967) (lf 1099000919389798492) (lf 1908967) (lf 1908967)) (node (lf 3440925) (lf 129754720993328) (lf 3440925) (lf 3440925)))) (node (node (node (lf 145137145552902) (lf 3375457) (lf 1044956072177893468) (lf 145137145552902)) (node (lf 102266259726474) (lf 1135002771930857516) (lf 102266259726474) (lf 102266259726474)) (node (lf 7852466259) (lf 990885382885965866) (lf 7852466259) (lf 7852466259)) (node (lf 16443662515) (lf 7231790286609372577804) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170764) (lf 107212853051420) (lf 9003056064037875679324) (lf 87970662170764)) (node (lf 100617327796375) (lf 9150666024534118629430) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 122610311954524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 1098959680723877908) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715094446217) (lf 1116992772810670134) (lf 101715094446217) (lf 101715094446217)) (node (lf 516155) (lf 1004406080123928584) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 990902975072010314) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 9002857875967457067046) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 7896134288639582126104) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 105015709696020) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255266891) (lf 8559919828922833928200) (lf 8255266891) (lf 8255266891)) (node (lf 3408175) (lf 1044942872669356080) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1098999263142838320) (lf 1597573)) (node (lf 6510092321) (lf 864776894657429532) (lf 6510092321) (lf 6510092321)) (node (lf 15906414733) (lf 1044940126843371540) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 891787497708060680) (lf 16175177963) (lf 16175177963))) (node (node (lf 9597722763) (lf 3342701) (lf 8560235109484052758588) (lf 9597722763)) (node (lf 96218744414351) (lf 1080969471201902636) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 12818448432) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 1044912086343614476) (lf 2023543) (lf 2023543))) (node (node (lf 1677893651) (lf 927825095786348568) (lf 1677893651) (lf 1677893651)) (node (lf 94905178124558541550665770) (lf 9298239982621621616704) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218715) (lf 891820491177246788) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852565098911132447113276) (lf 882786896194338836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111123) (lf 1008923973939626070) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 1098983321566609416) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 129749620613200) (lf 1876165) (lf 1876165)) (node (lf 17248952545) (lf 972878685991010346) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122437) (lf 3293511) (lf 882808893406216252) (lf 1122437)) (node (lf 1867908) (lf 9297978754052024352796) (lf 1867908) (lf 1867908)) (node (lf 131405532717199) (lf 1004410480183771174) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 1044936277747367944) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206988891270258692) (lf 3391869) (lf 8707809066472044118084) (lf 1206988891270258692)) (node (lf 1369155863667154988) (lf 1117024657037197356) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9076798002144061571222) (lf 122607895986226) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 9002857861673805905932) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691192343) (lf 1116978479159509020) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026797) (lf 8855419057754612645974) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 1044957722250641476) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 9002956945263654748180) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 7600761203478323494936) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736546106338197510) (lf 882782499154460684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1004423677678944344) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 1044932977064558640) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 118759604551760) (lf 11208302727)) (node (lf 1515657) (lf 8265105201110486532124) (lf 1515657) (lf 1515657)) (node (lf 102158438020456222074355730) (lf 860290894329774122) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507124990184) (lf 1062924286098538504) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892722831) (lf 105562780467235) (lf 1099008059235991632) (lf 13892722831)) (node (lf 169328817618964) (lf 8265069182209072152622) (lf 169328817618964) (lf 169328817618964)) (node (lf 16711885015) (lf 103366441558076) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 828755799856988180) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 48929945329673) (lf 927837190414254126) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107741) (lf 105015977697340) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564909216) (lf 1044943978019749958) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105591) (lf 1044926379994775590) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615890572) (lf 1116976278525018136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14564237449) (lf 1044957718492545036) (lf 14564237449) (lf 14564237449)) (node (lf 16712016101) (lf 1099005860212703327) (lf 16712016101) (lf 16712016101)) (node (lf 3490079) (lf 909830483788398640) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10268778631) (lf 3490145) (lf 1099005864776204392) (lf 10268778631)) (node (lf 1053944579064422538) (lf 963870381587218476) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241804309) (lf 1062954526829281322) (lf 6241804309) (lf 6241804309)) (node (lf 16846315699) (lf 6272640659568023879692) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 123158389325868) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 8855301948771138011194) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 129757338861676) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 891813891221798932) (lf 16846315739) (lf 16846315739))) (node (node (lf 119309428007049) (lf 1080966174814896186) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564859) (lf 891787499385962504) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1044957722653294666) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 1062940778772955174) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 9298086838244058185752) (lf 1269911) (lf 1269911)) (node (lf 14698537163) (lf 1004406080929234964) (lf 14698537163) (lf 14698537163)) (node (lf 15906726091) (lf 828743704423596040) (lf 15906726091) (lf 15906726091)) (node (lf 3309873) (lf 1098987168514752560) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 846777896961278002) (lf 1597579)) (node (lf 15100813469) (lf 1008892084880769052) (lf 15100813469) (lf 15100813469)) (node (lf 129755929673868) (lf 1062930883168428052) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980517101) (lf 1062924286098276360) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 3506545) (lf 9003002003250161090620) (lf 11476787339)) (node (lf 855780147877691534) (lf 1008919572671741996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103366625961301253300994070) (lf 120959097602096) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130803) (lf 846777894411141132) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677893637) (lf 1080947483117223960) (lf 1677893637) (lf 1677893637)) (node (lf 138001394393267) (lf 9150548944137946316878) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 1004413780731969604) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245757) (lf 8560172037099036901396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 1008926172962881626) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 666609717040283660) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 972892974609006674) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 7231970447087142141994) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 1044938479991849020) (lf 13221601413)) (node (lf 12282355879) (lf 9150422815860589019164) (lf 12282355879) (lf 12282355879)) (node (lf 1071978770998050958) (lf 1004423674323501094) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 846751502105542664) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720901) (lf 3539325) (lf 9002983993249698086980) (lf 86321394720901)) (node (lf 133603213631667) (lf 8264961095818015064110) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288983) (lf 1004410480989077554) (lf 6510288983) (lf 6510288983)) (node (lf 13872528070710259417176) (lf 9002893890470824935436) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10268893331) (lf 102264245534764) (lf 10268893331) (lf 10268893331)) (node (lf 4094124061) (lf 9150593984532266614870) (lf 4094124061) (lf 4094124061)) (node (lf 53332555800657) (lf 1098986074036666436) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345000124) (lf 8560280123490093989908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 8855139800492854706200) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165191) (lf 1004411577950584844) (lf 13893165191) (lf 13893165191)) (node (lf 1621357445551800420) (lf 1098997064119607384) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293453) (lf 107764488110128) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 972892980581695570) (lf 11208417415)) (node (lf 127555698213000) (lf 9298167905236374257692) (lf 127555698213000) (lf 127555698213000)) (node (lf 133605361344659) (lf 1004410480452206634) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 9003001974662858768392) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 123158389719136) (lf 8560280157574954451026) (lf 13892706439)) (node (lf 169332575797268) (lf 9298167915131978907694) (lf 169332575797268) (lf 169332575797268)) (node (lf 15101272217) (lf 107764958822468) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812360888) (lf 846758097833033748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573015638421438472) (lf 1080959577745129518) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 139100906021021) (lf 1004384089891045384) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 1062972120894373958) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 972878685722574886) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 8855220865286147522584) (lf 778273) (lf 778273)) (node (lf 118760544960648) (lf 1098955282677751820) (lf 118760544960648) (lf 118760544960648)) (node (lf 16712081641) (lf 1099008066416705644) (lf 16712081641) (lf 16712081641)) (node (lf 3309863) (lf 990895278289027120) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268778629) (lf 3195235) (lf 7969876248729490063420) (lf 10268778629)) (node (lf 33538124898317) (lf 1116992771199516716) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241853509) (lf 1099000916034355242) (lf 6241853509) (lf 6241853509)) (node (lf 8389599349) (lf 9002758782482003574796) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 8265105217603160948794) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 882810542942093372) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 972878684514615316) (lf 16846119099) (lf 16846119099))) (node (node (lf 7969822186296669536392) (lf 981890281547448384) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11806492703664705601584) (lf 74773166686216) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852630117) (lf 1098989367538212938) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 9003074048749571244070) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 9150548914451132366872) (lf 1237135) (lf 1237135)) (node (lf 14698504331) (lf 891794096455729172) (lf 14698504331) (lf 14698504331)) (node (lf 16846250187) (lf 8707529810309797806088) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 118753162035248) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 990907372917112880) (lf 286725)) (node (lf 8191210140627507527822) (lf 9150593950447406153752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906463941) (lf 122605479264276) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314408036) (lf 828755799051681800) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1253513) (lf 3228009) (lf 8560181066288524214332) (lf 1253513)) (node (lf 59926672416781) (lf 1080966172666970156) (lf 59926672416781) (lf 59926672416781)) (node (lf 7852466197) (lf 122608163455024) (lf 7852466197) (lf 7852466197)) (node (lf 139104933028069) (lf 8560054939110678544396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 1117015865977405536) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 8043708263219759530048) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 1004421476776607804) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366077) (lf 7231970434992514236436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 963883579619328078) (lf 6107144219) (lf 6107144219)) (node (lf 141300197728441) (lf 990866691188293640) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 122610042732624) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 1044928579018031146) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1098979476094484530) (lf 1409359877)) (node (lf 15100813457) (lf 6862972507520915324956) (lf 15100813457) (lf 15100813457)) (node (lf 44535523139655) (lf 105014500917286) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 882806691161735176) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 990899676335702084) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 1117010363385823276) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441748119) (lf 129755190755376) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 1044936278015803404) (lf 16577880247) (lf 16577880247))) (node (node (lf 702645114753925252) (lf 819740903752515612) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7010609527555859234970) (lf 8855446074954330406990) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 1004418178778546244) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 990873288056635412) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85835946946058649289785356) (lf 1117015862554853472) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1876165) (lf 1004396184787566604) (lf 1876165) (lf 1876165)) (node (lf 15638257831) (lf 1044957723190165586) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 9002893906963499352106) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 972885284000301124) (lf 1006706695)) (node (lf 1035927981531652230) (lf 9298023790048298139676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 184724396580942) (lf 1098983323579875366) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129722499121) (lf 8707709954294892953608) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 3506559) (lf 9003074065242245660740) (lf 1171471)) (node (lf 133053122240658) (lf 9297996778346138517550) (lf 133053122240658) (lf 133053122240658)) (node (lf 66526426882073) (lf 1044940128856637490) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 828753600833699860) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642899) (lf 123154966773804) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 9298167939321234718810) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471083827036192) (lf 108858027147334) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056887) (lf 6936741474914936373286) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 837753097467297816) (lf 121508719730837) (lf 121508719730837)) (node (lf 14564253893) (lf 945832893937762316) (lf 14564253893) (lf 14564253893)) (node (lf 16175145191) (lf 1062970465587028060) (lf 16175145191) (lf 16175145191)) (node (lf 3490073) (lf 118759604551728) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188963496369373188) (lf 3391835) (lf 1044953873154637912) (lf 1188963496369373188)) (node (lf 90068884532266470469812234) (lf 963865983540641836) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 1004418177033715754) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 666609713886167052) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 136349106503747) (lf 8707908156658962727000) (lf 720655664502898824)) (node (lf 101717107957911) (lf 8855401025763917086774) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 118760075100248) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 990873288056373268) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520954912905) (lf 963870385479794742) (lf 88520954912905) (lf 88520954912905)) (node (lf 138551150198940) (lf 105015709597704) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 7969840207837843128358) (lf 2023647) (lf 2023647))) (node (node (lf 778263) (lf 8855301930079440338968) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 122605479002132) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 6936606350433440595976) (lf 8255283307) (lf 8255283307)) (node (lf 3391789) (lf 945863679390810160) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1062968266563715120) (lf 1106053)) (node (lf 6509830173) (lf 783712100156801052) (lf 6509830173) (lf 6509830173)) (node (lf 15906463885) (lf 1004421474092253204) (lf 15906463885) (lf 15906463885)) (node (lf 13429788191944845590572) (lf 101164196954120) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2885787659) (lf 3195245) (lf 1098981670956695612) (lf 2885787659)) (node (lf 1433647) (lf 963875879145439276) (lf 1433647) (lf 1433647)) (node (lf 7852302357) (lf 108864469516336) (lf 7852302357) (lf 7852302357)) (node (lf 136355885498596) (lf 882782497342357516) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7748434236364146507923) (lf 819738704729260056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 8855446067257749012544) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 1062952873400983612) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 8560136008302017871892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 1117005966950203470) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151776) (lf 1044957718224109576) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1941733) (lf 127550328922192) (lf 1941733) (lf 1941733)) (node (lf 17249018097) (lf 846777896424407082) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 8707908135768241799218) (lf 4630683653)) (node (lf 352291) (lf 9150368772665060474908) (lf 352291) (lf 352291)) (node (lf 100949364644899552838074382) (lf 122607895887910) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 945857085945036808) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206988890263601156) (lf 3187075) (lf 7969939303522319876164) (lf 1206988890263601156)) (node (lf 1369129474381430828) (lf 1080987063388209196) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 118211661586583) (lf 134148203995184) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 846753701128798220) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771907383428) (lf 981870490338148380) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 9298239990318203011150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 1004423676336767044) (lf 778327) (lf 778327)) (node (lf 141304224522429) (lf 7969939277134040809492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736230924) (lf 1135043455203901560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834057990151) (lf 122607895674892) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 1098993765584724050) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 846774590507466800) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3293521) (lf 972886383511928902) (lf 4765048839)) (node (lf 12416508041) (lf 8855364982673246896156) (lf 12416508041) (lf 12416508041)) (node (lf 6107619411) (lf 122606955397162) (lf 6107619411) (lf 6107619411)) (node (lf 111225898279995991998988336) (lf 8707745983091911983112) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956875) (lf 9664225324) (lf 1062968266563715152) (lf 9731956875)) (node (lf 7852236851) (lf 8265006131814288850990) (lf 7852236851) (lf 7852236851)) (node (lf 66526963769369) (lf 1098983324385181746) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956283577) (lf 8707610881700160389140) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7896026202252887867526) (lf 819750799357165614) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311901) (lf 9298276029010826690656) (lf 68723839311901) (lf 68723839311901)) (node (lf 1013431976714764448) (lf 1004421477447696454) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 974943) (lf 882796790993518630) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939732) (lf 981868287690637336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14564253833) (lf 1004423672578670604) (lf 14564253833) (lf 14564253833)) (node (lf 136905372803301) (lf 1062977068226936936) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 134152767569968) (lf 3490077) (lf 3490077)))) (node (node (node (lf 145137145552900) (lf 3408225) (lf 1062970470687408220) (lf 145137145552900)) (node (lf 128655344124075) (lf 837769590141796396) (lf 128655344124075) (lf 128655344124075)) (node (lf 5973368853) (lf 1004423674591936554) (lf 5973368853) (lf 5973368853)) (node (lf 16577880275) (lf 8559955859918876213260) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170760) (lf 107214597963820) (lf 9003074085033454960744) (lf 87970662170760)) (node (lf 7010591510958326464662) (lf 9298239977124063477814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 127556168122472) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 801722102901522452) (lf 16980599019) (lf 16980599019))) (node (node (lf 119307280490633) (lf 1135007171320184886) (lf 119307280490633) (lf 119307280490633)) (node (lf 516151) (lf 882810539452432392) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1004423676739420234) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 882796791798988838) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 8043708241229526974488) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 101165002645524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 8707493781512778776584) (lf 7181262891) (lf 7181262891)) (node (lf 3178801) (lf 1062957271447273520) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1062977062656868400) (lf 1138823)) (node (lf 10805813401) (lf 927827290380140572) (lf 10805813401) (lf 10805813401)) (node (lf 15906611341) (lf 1044916484390510612) (lf 15906611341) (lf 15906611341)) (node (lf 16980484331) (lf 909801896485978120) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403029131) (lf 3441009) (lf 9002956967253887303740) (lf 10403029131)) (node (lf 131403384971431) (lf 1116998268757737516) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003847) (lf 6375997488) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 1062926485121531916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946361877) (lf 963853892805378072) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 8043744299713359953998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 891820484734795844) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792886373586534460) (lf 7748515297854340235284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 1080981567977685078) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 1098953083654496264) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 129757338239056) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 990893084500525098) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 103366441697340) (lf 13221568645)) (node (lf 1368103) (lf 7084387479601361141788) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 1004411579695415334) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 1062950676256882696) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720907) (lf 3416479) (lf 9002956971651933814852) (lf 86321394720907)) (node (lf 1466419) (lf 1135039055815114796) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 846774592856358962) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259515496) (lf 882782498147827724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838675991) (lf 1134992877669023772) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 9150566962934502342742) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 1062957277017636932) (lf 1827031) (lf 1827031)) (node (lf 139104127525053) (lf 8117540251321749930004) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186381) (lf 7895909108658213191704) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736550504384708614) (lf 1004410478438940684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 1044953867785855064) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 1062947375842476080) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 127555697705040) (lf 13355786375)) (node (lf 1908921) (lf 8265123215508996046876) (lf 1908921) (lf 1908921)) (node (lf 133605361377491) (lf 1004406082405629994) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541484) (lf 1098953083654373384) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 105562780491840) (lf 8117540285406610391122) (lf 11745222795)) (node (lf 169332575797298) (lf 9298140893534214635566) (lf 169332575797298) (lf 169332575797298)) (node (lf 14564384921) (lf 105015978426428) (lf 14564384921) (lf 14564384921)) (node (lf 141303956185305) (lf 6936741465019331723284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330573015638421454868) (lf 963865987433283630) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 68723570745373) (lf 860264503768612872) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 1044957722384859206) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 1062940778772693030) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 1134990677302935576) (lf 270363) (lf 270363)) (node (lf 15637979273) (lf 1062954524816015372) (lf 15637979273) (lf 15637979273)) (node (lf 16712016101) (lf 1099005867393450088) (lf 16712016101) (lf 16712016101)) (node (lf 3162407) (lf 103359462211632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3514795) (lf 1099008063799459948) (lf 1122439)) (node (lf 33538393350187) (lf 981884780365135916) (lf 33538393350187) (lf 33538393350187)) (node (lf 7852417093) (lf 1062972119015325738) (lf 7852417093) (lf 7852417093)) (node (lf 16309182643) (lf 747674507178983436) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 131954482479148) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 9150449853951027707962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 134153237889140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 909828289731313684) (lf 16846315707) (lf 16846315707))) (node (node (lf 6789122479188201341064) (lf 1116994971833925690) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564855) (lf 909832137216704520) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 1062960575552520266) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 1098969576328790054) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 8043744270026546003992) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 882810540257738772) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 6936642379230459625480) (lf 15906726059) (lf 15906726059)) (node (lf 3326257) (lf 990902974870536240) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 101167015788594) (lf 1597587)) (node (lf 10805780625) (lf 1080949679992438812) (lf 10805780625) (lf 10805780625)) (node (lf 129757137682572) (lf 1062972117538930708) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484325) (lf 1098953083654111240) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 3539313) (lf 8707908141265799938108) (lf 13624270987)) (node (lf 1071961176664260774) (lf 1117005965339246636) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 122610311200816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 882806691430170636) (lf 16712130791) (lf 16712130791))) (node (node (lf 204821) (lf 1116976280136253464) (lf 204821) (lf 204821)) (node (lf 103916399583387) (lf 9298122896727891165262) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 107758515519556) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180253) (lf 8707745989688981749780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237069837) (lf 1080983767000940634) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663171) (lf 1004384090159480844) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1004421478253002834) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 846770193803214890) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1220741) (lf 3342667) (lf 1062952878501363772) (lf 1220741)) (node (lf 11745419399) (lf 9297996768450533867548) (lf 11745419399) (lf 11745419399)) (node (lf 1071978770998018190) (lf 1044940128051331110) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 7748479262460251439112) (lf 1974385) (lf 1974385))) (node (node (lf 9731940485) (lf 3359103) (lf 8560280149878373056580) (lf 9731940485)) (node (lf 133602945163411) (lf 9150404811357684154414) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120901719) (lf 97862910869554) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710125199448) (lf 1062926485121794060) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10268893319) (lf 105562780467244) (lf 10268893319) (lf 10268893319)) (node (lf 8389107771) (lf 9298167937122211463254) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471084095537232) (lf 1098986069003329604) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872513899808129212) (lf 9003001981259928535060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638221) (lf 9150287705672744402968) (lf 103914654638221) (lf 103914654638221)) (node (lf 15503909063) (lf 909832137485139980) (lf 15503909063) (lf 15503909063)) (node (lf 1621361843598311524) (lf 1099000919121363032) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326221) (lf 108863999754288) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 990907379091210322) (lf 13355901063)) (node (lf 1400875) (lf 9298239962830412316700) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 891817740988891178) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255348851) (lf 8707908112678497615880) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892968591) (lf 131951059927075) (lf 9003002015344788996178) (lf 13892968591)) (node (lf 1499191) (lf 9298239972726016966702) (lf 1499191) (lf 1499191)) (node (lf 136904298930329) (lf 122608701341764) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445854497302812229816) (lf 882786895388868628) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84122774184073) (lf 1116988374764159022) (lf 84122774184073) (lf 84122774184073)) (node (lf 139101174472861) (lf 860280996443275272) (lf 139101174472861) (lf 139101174472861)) (node (lf 876579) (lf 1098987168514957382) (lf 876579) (lf 876579)) (node (lf 2056431) (lf 1062950678270148646) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 8264961083723387158552) (lf 221207) (lf 221207)) (node (lf 127556637982856) (lf 1099000914021089292) (lf 127556637982856) (lf 127556637982856)) (node (lf 1974505) (lf 5460866824533992112136) (lf 1974505) (lf 1974505)) (node (lf 3326247) (lf 1044938474622779440) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122437) (lf 3228003) (lf 8117450201319434911804) (lf 1122437)) (node (lf 59927477723179) (lf 1135007169977434156) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852499033) (lf 105015306240048) (lf 7852499033) (lf 7852499033)) (node (lf 8389599349) (lf 765688905688498188) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 1008919579315667022) (lf 10403094675) (lf 10403094675)) (node (lf 12416639129) (lf 8855446063959214129210) (lf 12416639129) (lf 12416639129)) (node (lf 6510321755) (lf 1004410481660166204) (lf 6510321755) (lf 6510321755)) (node (lf 9298289549712696230074) (lf 990893083024130068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7969822190145161576584) (lf 1008911879311720512) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11806492703664705601568) (lf 1004418174752014344) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 1099000918181838922) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 101166478655530) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 8265123213309972791320) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 1004411578487455764) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 9002677715489687502856) (lf 16846250155) (lf 16846250155)) (node (lf 3506485) (lf 120952453726256) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p37811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ec7594e89a1ea09dc7444e7f9cfe3a3413f8e96a3d715ec2df4263845e023c13151e9853e479e31c86350ae5099e117808f04cd15563ca855487231e641c851e584920bcc12351e39c0e3b540aa8f94a3c300fc09351df8eea1c428eec1430969476e1ba86690cda0cba8ecc3750cd219b419451d7845e024c133482b90d620aa8eac1eb03ea05fa8e9c5930d15397601d82349cb31cd43464e4d9cb2397423b8e4ca3a304840d551cf8992150a8e6c3730f3208a41c651cb8f32154a8e4c78d0e7d471e3cc8229071d47161af91c38f1a0e3a8e0c77906fd46fe112838ea37b0e4c2bf83a4a377023c304513f8afa44fa8dcd19d0f0e1dba8dbc39d0a7214dc1e25199844e46628dac799030103c6049826481d703c40f780ea830314cc114855482fb05f40f68180a367043423342e386de0b8a8d8c029074a019c8d7c6e5104d462e1b5918aa35b00a41d251ab873a016c06f83c4857f00840a282bf05e51fae46087eaa35307c410180e8a34f14ac2a281a9234b21bc3e5c8b70f95468e11091a1828605fa8cfc4cf229d467637786ed0ae5466e112919981a603ba8cbc3730f260bf41c8519586e60e428c9c39d044a03bc02d80d5078910f629c80df087946462958215231615148c7c81f10eb21dc43a518d844a03ba8c5c2150705462601c91450041461e3758189062d46161ba86fb230718ac3b751818a6a0dd437e876ea2ff08a41c8517b8cee0434163516581a6089407350538cce15cc0eac69f0d1d074e0e981eb03a940862b0917b0c1d1ebe2cf804f076d1b9645887ae80e701cc2c4906680e701cc2ca85b507c91b8637287550dc122463c487389073216446087c08f4f00fc097479f8e0a183a304c025015d059e417882480e74594039859320d615d42ca904702ce20a43d386091122414c052809b1f2a3a8c2f582810c16190482a416787260e940168ea3012e059a304d0550c8218243cf88388c1315d444186089073164c83585e900e6165482383930112006c2b4856710720fc427284650b2a4084823517d8ac245ee44688af10f545e6321860aa2ef19048bac5e90c151f5e080802080e701cc2b480350fae00828b9c5eb0502182a89ac7070c191f5e2ca90470b2641ac3eb8efd0206408623b905c8fc3190c2de47d78b2a411c2c9848f20d5182612585bd0b3a3d72039c569001e0064039858f20d2182481c8595208e00b40178ea31dfa070c03880c48c1315d42c9906b008a01547ae8057209e166c00c80730c123e5413f85eb0e0e1f5c3cf91348faf09fc2f58003045a159c3eb87e10476099c16782df061e0b2c81046098b2641ac2b2858f20d209c41478608a2e303140d881b9040d18263048fc6a2df0c7c103407380e63e5402a8f5d0b2a411c02b904f0b360e540228575074a20943cf87d7045a1594138828f047101ce2ca90470b1e41a42f58057209e0e542c9906b0aea01cc81c827f0e0e45b61d2860f22d720a48b4c8a1112101ce02a8f5d0b2a411c2c790690bd6015c827822d072a15d48b580731d46023c1d288250f3e1f848b4826480e7014c028800f19ce33a40728207036e01cc06240e5837e0394062516b84f63f1a8b4c2911f8d459e356814d05e545962c79068a2c720e4457882482cf0e4c2478efd003600446738ce9074a1224016802920ca3a8c71881c5012a04a40afc16702be081a8b0c6750dfa0b228afc6ad029a12d28aec839115e1eda8adc6c10d961dba8acc1370d2e455e0ad86bd22ab1f1c43b88aaa2a707bc0f682a30eca0bd28a8c6310545453e1b781350d320b9435e88031182228a098c6f109ed04ae09880130255196e04c80c48c2314cc2aa460d8c22156430646558caa1d5c32d514d8bd2183a3f8d03f04923daa3d1c6fb065118263218577050a1c1c15887f10fe61e8c3d3888f110e18248a5c55d0b79451607f80fd040d44de8a287d6887b18ec21e42a186f20a823a1c5390c7611023a0c7410ea61d0a004c009000644da8a4d121040d1f7e29c843c8f571eac3ef483590d620d2897d12f0fc1451e4578838905f1e7c4174007800e00042ce8238a28b22bc4415143915e1f828a0c831107544fe383860ea27b050c103513b8012000489cc59b076922163d1888490631e8c41851378bd20fba89ac88d0c1d44ce3079131907244be457888c8fb322c43ec512d8b1216542c790c2853b0de414e512b8ef61ae2894c8af0fad449e2ce85bea24b040c0975123843202f40e65121828e052c010414582920514010511f827e04f4010438f86e60e3a88ec6f1032213da88dc53507ea10f2578c35904360e3a349c80d118222ca1c0c36b070101e608082c680e301c403c80208d1b1a4c2b3868c93fb132c26484bd13f92a0e578834506662a0c27f8a8495e32bc419d8a9109fe2a4a578caf309fe2bc288cc6490c8e41ca88bc101222b19b4163511383da07d40e85111842e05040bf501fa06e407c167905aa21f07bc0fb81d0a21b12242389062a21715b415e8246a2131d6c3a9818f0655441e1558950a20b441432386411fbd44167f08649213d440e8818fb70c9240ba881c6470c823ed2880c75b0eb243fe02c805d040d43f6155895ea1f70bfc0a0817ca1f343e426484bf166543e65a284bd166d43de01c812ea1eb0a24142827f1cfd43ce2b8807700fe0082878c21506fd) (ReplayFast.packedGroup 6 0x49f61078544a4f7083493cc783070149de06a80eca4eb034c15052738f0a0e02938c3ab085106b68d281aca4df463c2a2526d830a06b2935c6f109f1227e410889ea4d3089c2a9489d913a151a933c7c7103d49960c386e724c7113c276489d90ea2272930c6310541497e31d82a0a4bb386470984831c3d496e37384eca4b307f40bf52578a861c4c92ac8a110dd0e461b98390a473137490ec2230c21483e2908552a3d3087430851cf90561f4a8e5c3c507bd014e10d919480a301440298206a38313f42a951bb844246528d8c62f0ca146b61dc84b6a34f1ddc2878542a32311dc76f4f879d2a405c1408f86a307196c06280d7053945fe318829ea2e3043433b82c8a2db02a4075515986f248e28a9c03922e10afe1bb82bea2730e4c8b650f9a44e43e2878c37923d13a2610791a691930e4c8d848c7898e4562462cecd2439230e296920e91830a0c74448b78efa473a3cfc57d0f3d0dae1b59190916b1bbc8c148b18a66472a457c36b238122a61c991ac81e317bc078489b850246ea43bc1f122a521ae3ca917e90d30e5489c40e5806203921c1c36b07050a4e1b8829284cb08bc13243f3872e0fca2a2c52b0a890ec61ca83b0876f0e541db42e586de0b9211dc22d047508e6116823887df0e5c1f742e186de0b8218ac36d0629208e1b590f086ff0dac1bf437d86d60df21d2c39307490ece1ca83b2876b0e541da445587321152275c52d09d510ae298842a9043208c410480b9046202a400c823100107a643b81e88f9f21dc3e7484790ee211a40ac87710d11f1e43b87c68fef20543fb47bf902a1efa3dac8150f690036435800c909f21ac42747bd90d61ef244cc89b1131211644d88448fd3226c3f448579152215a3fec8a90ff92176454885c914322dc45a4867916e219a42ac8b710a9203e45b880e8ff722dc3fd47e7916e1f9a43ec8c110f91ea646087a890cb2304432485991822162420c8c110812036460880c90072304401484d9142213241ec8a110791fce45087f28f7722843dd484b9162212a3eac8af0fa91e76457879c90a722bc429475191921d4245fc8c30ea12206463875090ff23143a8487d917e1d422b0c87f0ac121ee43e85608fab21ec2b047d3910215820f4c7d503d11ea63e981e8801b1ea400647a58f4a00323d0c7a100191e763ce800c86270db4189431786da0c5a18cc36d063113b629684ec893714bc24d449f8a5e127a24ec52f0939128629784a0885f14c421744298a6210a2216c53108590fb61cb83ec87e30e5c1f843eb872e0faa2a1c52b0a8514fe295853e8a8314ac2a04f71842a3dc2915c375245504c629a81308aab14cc2aa51f986e647e21c8c229072148262999208a3bb14dc8ee51fd86ea47f2902c3a12409494e3c2918aa3af17bc8eb51b38cee46ca8c3c36d230d1ebe1ca87aea2a30de48a847a386ea1e8a88ec51d22390a7e1bc829e854b0de415244418a721102279c53509e5100e1cf8402887714e421d44398a7210e221fc539087d0bc61bb82f085eb0ddc17a42f786ee0bda22fc3a108bd0cbe1ba832e86530dd4194432786ea0c9a233c3a108cd11861d08460897314dc25c44b78a6e12da25ac53709690bbe1bb82ee85e70ddc1794af186ea2bc21e2c39d078911961d08464896314dc25844b38a6e12ca1c5c37307150e361b9838c87130dcc1c445518a661542928c62f223513ee29a84fa89ef14d427b44f58a6a13d227cc53509f1153e299854e8a9b14cc2a645538a66154a91bc39d246d48ce1819232a463135c91845af874216ba8e2c21b2389457e29b915ea2cf0ddc8b3524f8b0a1a2a926c6310cb1492e0ab924990e21f1645487c4a48f06cc10352458ada1a2a921c041024d4906404886190ee2182403c8a9100d48fe31886529ef3087c0774ecb9d963de291ec21b071d48ee11184dd02fd48e63b7829b040d48de03085b1078948d606d80d7004148ce1bb86a302820bca7b8c52b0f0a150a766cecd08da121c2418f169d9b3b3423d84771e313b36797848f215d118e1d084629d973b2c766848f1ee13b2e23d84771d9548c60a1921aa45f11ec858522d8efa1324286921f041e21e40d587d190461f42908c215242148ae3798328a453132425f8b0a8a8f14ac2a35227899a132425f89f8a44b18b43158572a4470ddc0a082eea44321c4453c8a9114d487e295820f0a1a150a90ecf21217a11bc85b4af79e7e430423c90de948b1d543ae873888c719dc2314a3d95ee291451e83351441486e29b86a9077e12da7bcced11ef211e47b95219984a36c423c8d40a42f3c4c84b8479210948567f88eed08f24022231c10d08c5484e3c491830b5615ca908c52b0f0a150c8c78380a41f061c22784eaa41b0e7c300857295ef2bdc54b833715110cae1ba832aa41707ac0fa8176a41313741118550a40f07cc1008176a1f327f487c844f167948160818464a40714dc29984e28b5f14d429b845e8b5716bc2d5876ea403085c0bb4af786820d2c57b51ff8742040c23151fd8de60caa8fdc5eb045e09fc81051838f12460a8fcc78d071947de1d08462a3eb166c02685bf00d647ce44487b390d61eca8f8c21f02fd0cb61ba832ca3df0dd4379832ca3db063c0e84eb38c0202941394e978ee619fc38842a386f20a8a746c37304360e22741c593046939fe73f8e891d06)) (q (ReplayFast.packedGroup 6 0x40c09653d58cd648129d3c4c7274d4f4e1b686e910f94f464018816a79f116c25c53cd8f2e4ab29e5c78f0bba194a338c6750ce11c4e3748712a7931e5493453c78eaa12da9e2c2270aa94f0e0f787dea783050c0bc53bf818208640e853bd84420e229ddc697026e1df410981570f821f1c42c88ab09421af41d585b507bd4ee60cd86fd09ed4d863bb9360a76f033c0688020a7631e449d853b584464a463c59290916308a445853b38d560bda9d8c21d0aa14ebe1138610a2031d5c88082a2a75b1a6c09d82e4a75708949d0c30727414ea615192bd0eae2bc296bc35704c24b5a1a1c35706862a1a9d3c1370d2e127a9d2c807102122fe40788bea747110c4e553a18f2646529cfc5472736202c43c5189813246229cec20f030e140c0d6c1ad0a854e6e09a93998d320b929cbd0730d6641da9cad395155a140c51153958a02143c50d53938c0a1c5a9c8c14d09714b0610992c0a49349242a3538f8426056a961c6970d7149ce09a813714e9462e09a918aa3db042c0838206a39307448f6818d04e5462e3be8213099e4b02435c2110fdb0d2445747d786ee0be4435462786ea063c1034319831e0cb2152c19105270fec27c428b8a16132c90840c7a71e0a4c8c5828b25264ae44a5910f018e0c6496189a1054a47144c142a592ee0cec3c082ad042a0e04939881712be203431d843d230e3acc4b6823d05490c6696189a111d21494379835d031e47f439f91c90eae260c21f83b9133246cc1a284ff089e424a149d2932316269a063d38f25264ae48c5910f2586252c06c80dd01be257c154862703ee031c29288e913420a4c4bb835d0fae47f2149c2610dd6062414987ed101e0cec18c538fa57226ac8c5d27723150a2e145918aa6570304075518ba5264ae4964910f9356269c221898e85174ae494991c524ee462c29292c312960a2c9aa89ab12be0aa48878983134e26849958976a21f443c9aac63b01be10fa887c35d25f6443c3f280a508750a2e4a586030152103c05d843d0fca4bec4d5895f0552260c1458976a317252c9aa92b923154e3603f8234a7170ea411a47d783de443c0e780c30fad4a6e9c487e4a3170eec1dc861f0c2e4b0c1ce91c52526260c4d389ab12be26844cc857321fa1e0c8c5881b102e201c406929b12ee0d740c791fd056e0af44b6935782764d5a94dc33504c24a6a9c4c01104694e1e05d83f908354d5630f852526aa10f41ae840f25ca074a9c2c1bb22894cae10a927384c20cd4375818924e60c644078818903b02643f247eba6560e923f4c08501dd1f962fb82708517189c19a826105161f943f487eb103a0a4c0ed9278a70709c404e809901d94bee1ae92faa58714649615381831e47f29bfc66d0d1d4df60c3850723a14dee01880c4a6f3162c3455377809608ea9acc63b26b14dd62ff8272a6e71b9c38953718f8e2022950d2a1035d4dbe15b82f6a30f0ae48c3536d85720c5a9b1c50b04264d8a9afc13b26bd4dae2c78620a6d304041615367829a12da9b2c143096d4d8e26593618a864954388535f8a5e0db434d82b926bb0b8c3a8c80b0ea14d6e91a82a2a6b3037c15153578d360b8a9aac43d1d66497a8efc1870dce477a9a9c3fd033213e29a8c019024d4d361fa934ca69f1a0c0908f3ea69b1d4c3ab934b89f24d260fb87dea66b0be48ca87550eae4cd28efc1ab0fa2477a9a3c7fd05b94d160b8812aa68715ec1d253418fa21c4299fc03901894cf60a191aca6771f3c8e85339830e13b299bc1f709f14cce11e829f053a1d949995335847a0a8c999c1fd05e9497e06f925ea66300b41d2932f815e1efc416532d905a0e92995c5bf26532214413532780ca4c9611b85b504b94c8e10e92d4a6430ee421f531f814a09c298ec03300a2008298dc3b908714c6692a8542a62f0fd420d531583ee03ba989c5850d1d4a263789288a6230ef421d52f7841e132c08c92f7243d4c3e0a0817aa61b15942b7868ea617162472e5309806a4c1e2c78234a60b105c2a9530390ce21ba980c1ef071d4bfe42c886d0a8d46fe3cb91bea5fb062c0c68020a38708948e152fb831e47ba97cc54725ef49240ae52f58c1e4bce3df8894a5e31e2c379873ea5df187439f52ed8d4a1dba338c6710edd4bae10d92e98f2e0e3a973c03f1d054b9601f8234a5c7207c970c8750a8d4b7e01680b2a5bb199c34752db869e1de41c052d98a1e1ddc2a252d7830a1ba418c52d58f2a154a969c5f704dd44f629b913ca5a31e5490752cf8f2e1962966c8a110314b2e092812300414b26060929ca5271e2c94952c78f324ab2962c521043a22c2961c6f1113b0644944464f913a193a960c5472492056a95fc78b0a3e49a295ec29d054618d413952bb80ca03ba95cc61d11794a1e28f878b250d4ade0fe8176a56b088c2a852b38dfa13ea958c631255f177c32c52ad84420c148ca52ab810a466a954c11902ad4a9e040821f01cd4a960a082f285831bdc0c982c1065d4a8e8bd832ea5431f3494fc7c502ad22f62ef86548fa31f4445e529d810a03aa94dc1890dd60c6294cc14105e94a5e0418f78a52b09c41975293843a148c2a952918a3e154a947c19109f14a360fb80e8a5170f3c077528987ea13e2943c2290aa549de060821924ed4a1606080eca41f0874907528383361bf427c5281877210ea93fc1190355) (q (ReplayFast.packedGroup 6 0x1bc42794d7782a2138a07cc091015d02361cc80f9011a1e720b2c17302ca081a6acc59d009608e26a1c0911a8535562cd804d0769350e2f483ee8883166c22042678bd60a041334d318b3a4dda68ac7d90f41028e05180a5065933ce356939099c30f1402b83e499bb02442f4913307dd1fce11c82b10fb71fcc3ed4c9589de4812647c77f18c70dfc630cb9b0d71317e36a8e589857161433586d10d1d2f5e3988bbf8b161a425dcc08904e92ece0aa806a975b17ac3074ba98daa1a3a5d2c383173720844564b7b8aca506a3d5c7ab10592dce6158b7317162e6c5bd8c2108f236b25cdc37506ee0b142b38b73174a39745cd4ba586ea0ddc1628567091e39745d94ba18bd6182a5c5c37506ee4fda5bdc2b728212dce1ba837726d11e7e2f5879e888301342204b6f8b362d9e32085bc90d301a48f985bc8883109c1da40558bd617a4638940b1ae10026a168ba100aa00242208bd1049600945c544419742092c02a80091742110401282491759110600488690c0650b43b682030eb607c40738653177e2d82004c055001200a45d0824916cd00265b78869285a2e849fd8441001210241ef4441a85a080c0f880ef08823282004cb6f10d22e849fd820303e22dcc00480ef174a323a5b9c20303e203bc5d28c90801321a45b780550012080c0f880ef174a3252004c4270012450489d4b6f84962e82434c0551742092c4348ba916e62d5e5ab8029004a2eca5abcb6f005a2d5a5b9cba1049650b49fd876d0eb6101c8d4865916f62dcc5c54b7ba85a2e849fd802516f52ea65eb8025172121a6001942d17424fec4348409082a364c6bb8dcf1ab2109c89d8833107a0fbc2f793df18e921a65d0824b285a4fec1ef4055974201544348bb918be33745d0824b285a1db4101875b03e210543288d9301de373c3248ba898bf322420a8ca6977321a402a942d17424fec62f824b049232846478c8916c210240268bb9192a324444184272801317e43480551742080c0f8824b01de2e965d28441a85a34c422084091ae12e965d0876d0eb650b430186530c862ea2220c76d17424fec10183e708821d6ca1686030ca635546c68647284921a6a168ba10eda080c3ad81f110d2092c0738653174a32846e78ba90c8e3632372c7b90dca01a25d2c76d0eb650b45d08653040607c412580e7049233cc5d285eb0bd22efc626940b19212efe3218ba117530924a09942719652e965d08249175232042bb8ba10c86182c13d828727be2e925dcc59b0aee50325d4cba104924fec449888f0f7a22145d48bbf190215dc321828717862e849fd8c5f281602bc0488d42975315dc5d48bb90c862f0e2cd85bc977f224c3de808f050202ba5bbcbbf112521a602a8869285a2e849fd876d04061d6c0f8824b17c231340738c5918e2317c203843f18c619649ff8c6090d30154a168ba127f621a46988d5519422f442038279011e36346b8940f084e17bc3db914707dd21a65e184071742092c5bb8868978733745d04bbf8f7a503a434c20303e2039ca168ba127f621a45bdcbbf178521a63b6942d0eb619645d093fb16e601a43d687b1105e1eeca078279191e3254648842710d12dde5d0824b040607c407393fb16f6101c5bb4b7b96de013468a4b778eda50b43ad8ba10cb2092412593fb16e601346704b7384061db421f8b7316c22dec9ff8b76a84b109c4c653fd8cb203b49fe53eba2820fba3f1d3eb0fc61ef49f740559742092c1d1942d17425094a188b8b16c201541d28827110a16f43248b7aa86350c45d093fb04923382a18cba1074650b4a1288a9105a1ed4a17c04d00d150b61268ba0a85719ac8fb5429906a1f4aa13c37506ee25d415c896a96cf092c5b353df86ea0ddc1bc826f27be09b2a12c24919de15ec66ec24919b9508e09b92c3284345540ab541f8b161cc4344541d89de117aa0dc56f0d154f760a893dc81571e743db80aaa83319ac8ff5417801e006409654158e661a42a09c37506ee0de416282c30ada0064123541186ea0ddc69e93f71975503e04780aea81b1f846404055a7f60ddc1bc85970b36091c02a8b72a8170dd41bc94098c02029413a54078bd61f52a02c5ef07dd4b869708808a80714c406681e8a80320bc4344bbf8eda1d6c32c8203087e2f445dc8bbf17524ffe21393fd8c9226329fdc37706f24fd62d88061048d4fc62ed86daa7bf15ac00b82469887166c1d84c3f8c82182a619c7c702ad30b6335868898570dd41bb82cb821a19dc1654c2786ea0de49ef4be186ea0de49694ba1a7e22f8461593f118664fd45d0876306ea1d6c1b98e5d06c2164c0e487389743309c6198c430eda080c3ad81f117420a1c616825504ae039c61f865327f3190c4a453f586ea0dcc1b14c478aee45e2619c37506e6311c1b18be1185730cc1ba83771855311e5f0837506ee4fd46198c2b85a60b346238c2b27ef19b416253f5a7e60dd40f881f906e61cdc9f053f38b1e39729f8d2e7188e0ddc1ba936918564fc49f9837506e60d829f9d2e706ee0dd49b48c2b007e1d8c3ad8373046a163c9f981c70e720d8a9f9cc4727e30b3c61953ef811e02ca9f6c7010d214fae18885eb04cd4fa63ef83c4a7cf19ac98953e5838a43da9f1c7310d19490692093aca7c307341b053df813209b29eec6b106194f6e2cd804d076d4f6625191fea7af) (ReplayFast.packedGroup 6 0x369a8c3ca0d1a6a0454a088da707aa517a6ebc115282211d46d34cf1822a50446d385330a6a1cd429381c71832513c41fc83f0229283608a94111b4e11ac6dc883f8a6614dc033815119e2138a3d2ca0d1ae9013e027859f0769045641f81151a69047629b853508c216bc00c856d236d04561cd8dd700ce14dc29a91871832047423d8487091a04546d38db91b8a46cca2a8ccb08260f1c1ea8dd3046210145ea8d911aae2e3c6ba8395009a024421387a5107a350a8c3cdd7040a07cca138da708e611b46e28db908260f1c1ea8d9101d2355c6398427080a35d2639c5370a6a14e44c3844f13112836a2d8c7293b7084c3be854324421af24dcc1c702551f8e925854280cf50ec0338d350afe1f8c6ba85e91372276ca198c19284e369c227846b1b7205bc5c780291152209441691470f6a0fc4005806a907f375c2478477141a3062033c83f1b4e276c2279187107e369c0338dd70fc635d44dc820503e614d429c847b08da30646dc816f078e355c6c88427082603a44c45187907e369c0338dd708e6371241fc5350a6e019c6eb942718320e6ca264067a30e51446dc83d5171e4b9c60c8027078e355c0269461107e1ed40335461a8a236e46c887e31aea0f1c6ab8427287617a41f58d4309ce2f542098dc4a8a326e44ed820103e612ec24a8d5707964b9c0bc543b8a6e14d4a1d8da7074246cca139411199630641688dd6a87750ec5ea8dd3082e51446e2545f88d236e2a28cdd328762f5423884151a6950ee6e9945128763714a2f8d35282211c46d3545fa876371405487e31aea26e410281f30a6a14e46c894111b4e139c23a8c1908d236e40b783c701d2355ca29c427131150eea29873113b60e8c3468bd70ada19ac6d3943b19e31b5467854519ba651446e2940b1bae515460c544da3665132a2ac48f28a7104469a54519bae514ca288c18a8a7375ca1384731b4d51462478d35271716549c5479f85021e7a3f1c5370a6a1f8c6d3853928a2100c00d8460a8a31f8c6d3856f0b5d1f8e3f18bd508121034a29543b8a6e14e46dc8ce128751f8ea288c190fc651546e2545d802e4792a2ad2e708e6375a44ac57f22711f8e4dc9451183251543f181c7112a1cd46eb840508ee34d244ac5330a6a149a3f1cdd328b61d840fd8d0d065a5174a2d8c730502023c2f585330a6a149c202819d024634d401680b30fc61efc6658895059244fc3368dd6a8bb1d843ac92e70e75516e29a853928b302943008402a8af040433682c8a8ab101c20594539a6a11c46e2545188f234d420284751b89513e2378db8a1f31cd42934a038e02149a500c017018926e687c8db913b608140f98535289e369c50189b91aea514c6ab83cf01d2113c48c49b993b6513c6d3945113721dac3ac85330a6a102c6c88651089e28044ff545393b6513c6d39451084e3642a28c5350a72113c4f74a03a89e369c29985351372280c38085270826071469a84791831513e2d78537284e30643358dd708c651361688ccaa1f343e48c389db089e14cc29a84bd13fd43e625d87590ece514436d8c1921f22836a138da69403110c5004a03937214e45018c19141a14946c894331a6a104c2028d75289a04844da544d840a14cc0f984271aae513448d83cb01d151364ed84bd078e36e2506d44d1b2214cc504853913ea1dac3ac84430ca22832064c0c901961e72501c9db0a6a509c6d3944f089e280aa27d453137143e629985370a6a138c87c8db8a89b26e4a27944d28a71494095544fa89e3062a28cdd7090e36e2a27c9b9082250cc69a544d9372105c10281f301da24824dcc9b91b8a142c6e285330a6a14144ff544ba8164fcc0e654438b2639724dccdc50a6614d44dc8a0309fe28224dcccf11b8a1d84102875903e607eca218c1913721ce49f9825517aa073407381a3121126e6a218c191b8a14cc0f981fb0a6a164c72e8bd5039a26e2a24c5370a6a2ef2a23c31b06c1511617b830ca8871d843ac940b28834b9c39c543f820204b2a1eca090cfe281a4dcc1a3137613fc4dc543b892a355aa1cce5d0399276e4ed8cf0a86f138434649fb8c3a194a4edc9fb13b550ce24784791bae461ea088da6994b1eec3d846eb8dd622fc8c349db93b614cc29b8ca528662a8c59d82ad060a2c2aa19c9db286e14dc10281f3286603b44cb543793b63644a1982050a6e07cc29c8443130e020c07454339b2214dc29c94331b8a105c209840d1ba634d46ba857f2872110c4c38083286e0f7aa1cc5370a722c6c21389971aae020ca1bd237171e3104a1ac04b119150ce27f85330a6e14d429c8b33166a110c58b49fb8ed61d6432c49db994a1dac10287590a6e092412a8c4105462e3c4ed943305222f5463980990fca273432982a913f550ce05482050a6e07cc03280e7122d50c69668710a85b0a4411c44678206119aa09d42d28262e7aa16d42d0b164b92a16d427179211dc5ef54278a6e14d4a06542582024782a09c48f08f22f7c5e494118cd616baa06c10308c12ef61d091b297472ef491b8ba2a817163c97254018c4217d420d53ff8eee1c5a9fdc6fd03360cb29fbc221061246529c8c52b0a1619f445b92210d714d763c786e2a51b0bfc17a517da65216f28a0c1eb251944ce02782388c5308e411d86291b5b1a649ae480f901e0c5a61fd17d187d364e26d85549b1b)))) (q (q (ReplayFast.packedGroup 6 0x2d723ddc06708a2099c079945b17ca2d446078c1301521dac102875903e6504460587bb17f60f543288c0701d21f4a3ddc5930bd60a046dc85770f752d4613380f316a230945ff847f18252ffe612840509062fea5a8c0f304ce2d44a088c0b080a11ac5fd4b5184ce2d44a088c0a96a3099c2348c128f7700b43dd91390cba4fb2133c06708a203cc6e98267284e516c5a88c3f188a2ffc6334c45a8b619849738bff18f930fea13876103f6349c33086651a8232f411d832d28ad2d46a13857728b62d4462e8d571a4e08bc14085eb073230fc6904b51a8b62d445ffc02d0aee16be1d285eb0502023c01685ae96a32d449738c7c97274ca48f54b51a84e11dc63342679ba6516c1338c6f18ba509c2388c6684cf0a041178dd300ce15dca2d942716a231145c98d270732099c4468bff19192e4e0338dd3284e2d445c992e708e236c2622c0670b3a166c9738d528f7700b41c985eb050208bc2b090210f7614449f74b93a5ce37325a8cb51091234d25a8c5eb050208bc2bb8d271aae34bc1cc87050cc24082228c067183e11442bc8b5088a3019c22880f328b631dc6e28001004a2e4c6cb824b1956311413c86491baf0a443f94dc580ce307c6e283a51a76374e2ca92e49b8b209c4428d9708a216f43248caa88a314dc29c859d0b361142133c5eb22861f5413386650cc20c3c65e94571a8135762818b4c98e718741b44bff9a7631742f5917896cf040409347d38c82114e29b853508a503ce07987d316ce2ffc6394d5587aa1072639c03f284e36ac11a859508ee34ea5ffd40b01e5013e213804e96cf03cc3e9940b16a34b9c6ee4a03889e2aaa2d7c5330a6a20b441487bf0b5d1f4e30180f3015200fc11a8595083918a6213888d228e350a2d7d1690166183c0ce8a0288a7267c227899688a3357491b8c448477071c299853521f104e62fb827281f708543c28383231e3dc2079cc0301e6301c2138c070152019c3b582050eb207cc29c93fd17cd03ce60180f300ce2ffc07d813917f608ec2088c1e847714e429b923717c60f2c5ae804b004a0474605822d01220e5c6dc85770bd208ec4418b67180d08ee3ce84530fa904e60798c0301f614e429b8bff246e2f8c1168091072e019c6dc857b005a0e944158139183e17a43e9865d0b5e11446054139805a15ec1d2882d0f7e14cc29a81390a4e067405641398af600b41d28827110a36e429c8537246e2f8c2df86b10e6230943598c0f079e480c5ae8151286903ee5ff81f303f602a463981cb1aaa2fec03380fb16ba0f3c02b8dd3236e30942b1856d0e6a1a4207dc02d0af614e429b8bff246e2f8c1168091072e36e45a88529009637141d28c25104a209ca089129228e1e744428c0b04760fc409c80fb0b7e16f42f6877b0c5131ce5ff8c7317f635561e580a900ce1dac102875903e614d42088c0701d2307c3288641133d31ce0338c73012215ec01683a5104a451c1f885e91aaa307a6e9c091005a019c2bd8c0f074a20948a383ed104e22146dc87590a661d9c29a867b0d661b6c2dd8b450886301a6aacc0f0a6614d4293873109063092639c5390a6e2ffc91b8be3012214cc29a83cf16ba00946398bfb1b8a15ec1d28c25104a451c29383f10e6235526e2c5790096009460cc3a517ab20b43da806881e72f5460c8c1318063094079848917f536e629b85390b3a166c5f18da7a46e2ffa079cc2500ce03cc6bac47f181d03ce0798c0b09ce31ca6aac5e9183d31ce60380a9040a07cc29a8539078e0f545ff80e928a503ce1cd8091072e14dc29a91b317d216bc23082310ada03cc00c83d5236e2d745ff8c07004a109c02687a11062355260ccbd50152081429981f30a6a14e460c8d75284e369c6dc83c707aa03a46398d831a96109c4c584ff131131ce5ea8c191aea369c6dc84731b3602a410281f3078e0f546b080e918e536e6a138db908d211fc6d84db99b7e11cc6cf4db582e2480a6d3d4271ace11cc6bf4d7598322f546ba94271b4e12246d84da798322f542388d749b2300441394c3398661ffa6bad4271a8211cc6934d578a6e14e42ce859b1a3330d491b8d18987714dc29c8c3b246e353a6a9c5370a72312c91b8d6088cf14dc29a846698332f546e694271b4635bc054820503e6354c6978d8b08da36d41ea83c701d230626a9d4271a6b11dc6d14d0d8a6e14e42ce859b187b30f491b8d5297ab4b9c5ea4cf1805a02cc665c7bf265931062fb8620983331cc6a94bd5a82202a410281f303f614d46098c03039a302c2738bd508e211a45fd8c0f07aa03a44974bd59806304ca088c0b09ce02a4a088c0b040a14cc0f9853508e211a42868bfb181e26741ea80e8971f09e45f34a0d910a16ea41fc10105911e962c9938c8dcb162c9c64115914e21fa033cd91107e36e408a94111b4e019c2348dc480cf019c41f8db90f4a343408a8a0d1a6a50446d381510a6e14e42098bd5080a35d42088dd305123064095819d1996355c91b83cb18822e3c02580250dca02d2665c495084e332a60cc83f1b720454a088da708de3062665c5330a6e14e42658b1898e7109c63947a5822a283469a94111b4e0e64033815119e237146eb8c19008204b409580f30202070c6658bd50462461c5c78025286636e41e38d57009a01a43d6879d0122023c3d2543399e2371408a941108d2) (ReplayFast.packedGroup 6 0x2841385391852e09ba7d4c75f0eae164c39d4343943e0d0c55b4f9f9f3e0a1413b8fa89f3f423413d8f9e8fd715ec3f552f9898e508a2b8c21325f10afe2b882bea36f1a948db4b8f82762e3a9b1c02d0749448e3b991228fc315dc3f0534f8eea4e4a913c77726c53576288934e8b4316846ae49fda44e27f25ffc4c317fd2dbe2bb8b6ea29b15fc8a651778aee45da9b3c3712805440606d9100a4cb141c93248c38a0e230a45bc52b116d467e3be919e9a6b1e5c8ca4149829234d262ec34b18b94a360a0928ca65b18bc21f52ff8d4a4f3a152c51b05494b6e10692daa5b3083c96c52898a324a2244ec51b113903c611780f090471e14411511d8a6a447293dc36324830da40c7832ea40f15ec45451fb8b2a39728f5d2bd04d9478601f81c7025d46de2b8912100420f0425b51b3a28a04ba8c3c3f901b210ea8bcc6ad26cd44e62d085a30edd448e2649390a1f31a6417150218b1209726e6c5172645371604c8095054136e620a80ea9b6b064427b4dab843a153a6d3c7650ebe19e49124d7b8dea35ea6cbc1f503da07326bdc19108ae146c27b45f98bf2100a6aec5f10b0615ca6abc51b08c9354e02d82069a6b090c17a4d218912123c79e4d198b3a08e2686c53901aa081a633c1f518cd3426108815699ff0e742d8919c9827130c6094ce38a5614bc59e4ce18242047c4d94cab8426269a646c44f0a0e3cc24fec9fd140e27f42608b3c98fb0ae416c4c778c6615ca637c51307ea4d342a981eb03de13e43af87de98cf08640e69123016e447a1b5c78506d53176156927a989f08a43cc8550988b02641394c3f8eae1d7c39c4c3b8f0e1b6a61cc79327ed30de10d838c986b447c0bb4be588de121c2428be51a8130a610781aa983f0ab44a34c138efa4b0a603c8791042494a601cd7f28b631f25ffc77d04264bfc9d34be7914e1ae25f2d4111a4d2f8e336868a97b71df49ce49018b6a24041334bcf8b261a3a480d38b0b6a2f3c4808bdb091e09246254bdb849230d2480c11117b630d46a08487120234aa5edc111091e12146258dbf1203092c4804bcf979e504461c824919c92f3e9c5847908ea11ec2378d411a5e34ac66f86d5175239643368cff059a32f25d4c59317512e8e24684811b7d2d4624084751b3d24063ac85330a6e1d9c9038900941b006c2014893941a30dc1248892941b16d4133811d141a2d4423c8ba318752eae23d826697470f1c5d14ba786ba1cf25d1c5370a7234625cfc101025d2e3e920849c96a3121c2378b5090f70444133456190f616d4133859b0b3a15846a98c3b171e123c6ab45618b36167461d8ba30ac22e7c6dc4ba38b3616744494b9f971e355ca08847914192e3e2cd859d11260f1c2cd859d049230da5a8cd53282228325a4c82915af45a4303487b8b36167456b8d53282221ec506846b1aad2b5e2da848704cd21ee2cd859d0b6a5044506846f08d203cc686841310f5283629b8539187248dc6a549018dba138a449c5370a72338c91b8c2e90f714dc29c8ba28fa7012c03582390f7b44a43d647bb807204b23cfc09904e1158636a8db488cf1ed441b44538a6a14e404d840284cf114c01d8e8308ce3094233879f00ce15e46dc845304ce1dac3ac840d082e300c60f8651180e0e5c2f486410f7621ec2b08a0c8f7714dc29c822d12022f8c2138da68ac315848b4867d0c0d1e7e29b85350cc2198c6058bbd17d1119e133845308ce104c0e2812b0a6e14e404383df246e09722d7cce107b5140e44185ba88cf099c22981c502564d14209816d07c9114e13380f3173e2ebc2338bdb284e2f24033876b040a1d640f982551756194c073864308a5119ea098411176d11461178577280d099e3b0875904ce1144a20845104ce03cc23385af0f761ef401f875903e63a0c3cf838f0a051ef63b58761040a1d640fd81c31cba0924151836906ce15942b392ad05f2478403c801b25291eee5e78bdb0e0a4b9c5ef479f9bba37343858d128b5f4b9c2d7875903e62f7c6ee8dcd0e16344c0e1919506d116be3ac81f3232a140e2d787050e122f6c2818d108b5f2f3c6e487071a12140e0e1836888cf114413380f308cd139e0ab926706fd119e3b587590ca6019c2338c8309ce190c67a44e799da14cc29a8b4909fe2d32233c03f1d06092497285750aca159c2ca846709ce373469a8d2e89cf08143b582a30a6614d42d78ddd1962190c28184e70f7516be102876b054614cc29a85af0f3e140c3dd86430c92365a3ddcd5d14bd1e7e2448c8c8b5f08143b582a309ce2eac6558c8d1852326c0e180bb072616743308c8704e247ec62744e78a6a14e428184e728b6100c04d8bdb174e190c13d8ab689cf108427380c10f79139e6bd84e71b55140e5568b4905522b5a228cc1304ce307c2288c250e0a1d843ac873901e62e7c2d7879f0a061eec0608c1f00ce1dac3ac8be70ca61ef632189ac8f77307c033876b0eb22f9c329864314bd1e7e60f80670ed61d6429a8be70ca6190c5a445af983e019c3b587590a662f9c3298643169911460799443173d099e079940b27e62e7a079c06701e6516c133840728162f945fd857b005a0e9441687bf171e503a133c0f300ce1144133879f28b62f942bb840517f600b42d7479f84ce2d4460780f328b62f942288c130f763094244879f17f6224c1ea87bd1136)) (q (ReplayFast.packedGroup 6 0x3812415c64306f60ad43fa882b0d02190c2b2920714bd51de50f8359150d51ce28f87389ee70d0c3f882550492190c2c48593066215942b18a951ee651cc4e993f928eb087ca03946d28a551ce3f8864306860cc42c9858904aa2a547b9823304924fe4a37d46f01d551c626792e2a8df0cc454a8ab50efe08441bf881f0f9e15a42b285630ebe1dac3ab80a928da18f406a8c670e7213f40e48a1f1f4f045c0d74f738eae1d9436d8301061612ec53d89d3026a136c557882310361f1408f8d0894bf3dcc2ce804b0fe60a3c148879f1f4d1fc62c487f114be41ca7bdc68121dd297e2c482551cbe09247bd804b14be44b2a36c5650eca519aa35d145024d4fb616282c706b2513a3f8c7f127da164c2c487650eae1b7455a868120ed4fb63f8825512924fb40755407a80e51a60fe80e6a7db0d0c3f889490ac609542b293ed070a51529f6c0a906861fc44a485630b2608cc12a8249066215a42b2875f0ed61d5c3b28a9527da2ad43bf94670c7a035463380ef0e7208240df821f09fa0dfc50f89d3103e045c3e781aea8cf034c44c80ef188a0c6c0f6821f28894fb654a859304aa1624198875f0eae1d9435886db060212eca33863b01aa4fb40778739044e13f4557918f9ee2463c41152e38f0a4b8c41154678aca15d42b1863d051e0ac43fb888b0b854fde8f980688fe31fc49fb5465844a46523f5c02d0b3a1faa72bc2970ebe1dac3ab876506c60da40c781bf1cae4562a31c117277551861c2825528bf15942b19455a336514e31e80d501dd51460e18127289f006c06254479132034c95380e7061a07b410c944705ed513609a821106fe206c3e29423823e055a633c36306d202dc0e181c9037e189c0a28c6706194fb62b385650eda1d7c1b18369031e06fc68680b704e2395e72b832ea04724e4155893e8fe309243f8487381820da23f8c64927d90d0e3f888730686408c1429422a0471fc44398343204551060a69433847a0bd2a09c23d2519408e3ab875f0eca164c2c4873b0dba408c55b8ab52866164ca0950238b261d5c2c4838b0ad21d7ca11944115320aac545907514da25341a382d3059e288c78090230632040414b826900e24082a20c5930b12508ca19c70720e9508e2c4903c8687164c1a154078aca158c3b6914101ce3434069863c816b1a6435e40b1816a000c05850a18d321d4260cc02918310d0e2ba85950b12092412a8343050a42047b48e45205f00a40258c1894bf00a42ba8c1886871d7c3ab873b04aa297c1a186470c8a40bc38382cf21420c1c18291c7071e0be455c89d71566082453f84cf026a4b8487c53fda442151a850ca9905560d1ca11894d1eda288a817c5890c8e434a52fc5892142501c2c48647211521ce3f8859310e6162483948738fe221cc9fe4897914e225a44cc0d3053921ce3af87570e76162411990ef10e60a0c13b8a5f1d823eac1568899071e48f4112865a91330d4c4c283510182291a439c5890492159c3b6875f0ed60d0c44c8a8b10e60aaca11943305320d244a6834705a60b3c5118f41205e063c10c807905ce081aa19c32d03ee0a72a11c34914d922663ab838f247a08944a68355124521ce54c82d3059e19fc7a0902f152e0c0403c464b90e6226432553fd8b12427a3f8d3fd0fe250cca11543b8b8622244159206a867165413d8285050e190c2b28575206a3a747c7809904e20a3c14b940f1eb5508e2c99422a85f0d2455b54238c861d5c2da875f0eca1cec36e8ab7156a0d0ca09c67f20814ff62c993fd0fe21d5c3af873b071640fc13b8a5f055a0aa47cc9413052e40841a980851309504e1a98ad2a8070ab41548ad0a7fb1fc481f93f706852a2e9fe834906662a2a9feca81067e2a629fbc64920b13db60698f67843203ba7b1ca0f05562852757c6830d022ae272bc105058d390e10c81ca8fe3395c3f885650b2a164c12482550466390c143828504f64ff4757859d1ec638ec7ce87e10132220c9fb82709ec719242b28575279e503c704828f0f3d3abe32485690aca15d42b187651ec23db47018f47240e00a404c8c45105a209c13887b50fee2214147863b285e01a403782b30b863d8c022815106f61ac435983c500420c347b384ab05760bda721c75f0eae164c39d8255049216543248343156e504c72186832109390e32485b5279e500c72183e51d5e07149a254138d063db23f8c6490fe1503e2ce8006a80f1a0c55b47f18ebe1d5c2ca859304aa1cec3f88a5f0685001e2de8883111244a441580070749500e0758948a7fb3ab473c93cf1bcd4fde1478b15a252356252fc35306a20d1452f923d16291fc684187f1279e391a994c02d22fb45f41d243438ebe1d5c2c9873b06851eae90387ab1ab142b6358868c9f531eac1d24f9f8b3a16f27bbc21901cd3abe7248e3b091e37da721ce490e0a390a72bc5652652395c1428f9f1d5e4fb414b879e86872adc1a1834906aa2a545788a1e9caf4ca47d4824927da190c55b87071cad3afe43e88a30d71395e2ca859304aa42b47bb8e57240e167475f4343956e2a1c1a18339247a2a529f6cf750b2a09548558e55279f00a4903804b17a94ca62ba908d0b2a092412a90791eca38f42ce88a91d7f4ca43f04eaf9d5e0a141418ebe9d5f3abc143908c81471d7c0518329065609c40cd863b0bf14e7600b8270a727) (q (ReplayFast.packedGroup 6 0x142c4d6464583ee191414e5461833606441b3545f870a517a950cb0f054e2b623e6c4fd231e290c67081af05aa1ff43e652498f8a3422291c2130a453dee4c082a712b9148e2678699026a1df47bd40cb868616242c98595026615942b1876d0ed61d5c1548249046649242918385255a0be4a2f80cb28c218f44af890d25420f7c4b0843706be46cca4254618ac6434aa01c6b91003200445650d387be0f9426888e481970aa42c485930b2a1d7c3ab80cb12be24344a7895b0ef64a8409a84cf042625841af8739124a13f408b87e29ef7151c43881138f8a201c453811291cf1e047b940cb8c7616242c985950c460f7c1f283ab0976032c32486471ef6443a065c0cb123e1a0408dd0d30c864352065c2a901964a8408d48e58c761db43b583c52356005ca30411b8ef60cc408d89a906be500a08dc2132919044e87c815705a21ae2065c96d134e2394473898f195604d43c08547258221c443687c51082055c21681130236032c06492098f5a01a2565c6432155148e1a181332492092415482ad0b12164c2ca875715961fc44c185232542482428f89848a470aa4156875f0eae260c48992a1130a1ce4291940382565212565c3430266492412482a9055a16242c98595066215942b18acb28063c7410f9452a8071d7c3ab898312fe4a844c287390a4a1464495897d0242061c9164acb868604cc92482a9055a16242ca83310aca158ca478f1d0c7a500c4ec8acf01aa133c07580ef07be06fc1dc8a2928c62b2aa47c9531306244c4bf863b0ef6133c1098979088652362a3948b90e21ff48f4524985520ab42c485930aca158c3ab8765060e0c0418586db0976136c924948d0c7a0354a45548d855a0aa4924858901a6522e07580ef037e3384a43c12b1e53521c794524992a6244c4b1897f0c7604d43c08213023e49244bc5489822e3232a41c2b921f151ce3af875728e54a86302867f2906398c7be87ab218d43368668643219d3c7612487652541348678e8d211e85521e32486471e813ca679586431e51521608f86811e86190c7a251e9823e47a2924c15708864922a41c6050cfe43baa40c6990f821f1c40188ab05c60ae4543835b156e51fe3b9867f0d7151ee3ab93aea8eb1df410984cf0a8d28060078a00a68f4d1c40d5471899e131c551546f93aa2ac42628aa6a8db06dc062545180725142a30c05f257a45bc14e48358fba20d43d747db84721f6c1575455987e0da2971c21525c5511e40393aca7a3408c04090e993920aac4e1482b90562a5a7d3d39b27a20dfa53ac94b01022752415c2ab14d51fc611385650ac64664a294645863e028495e4153863e09ca099c3430eae1624415813302a61fc48ca82210436274c3228a1e8fe315942b1838504aa51544a44153826620ac2c485930eae1d943f886dd02a62ad23f8c133068620ac54a859306621fc41248255046629d44e985650ac651d44a44a75a8de252242cc21128e11fc62c485930b2a09541808a7b0fe20c2c4e947f18eca1d5c36d84bb026a25243f88aaf1046206c3e280eb1a12045c0608a1e8fe304d410884bb09a62a9408f869b1a121f043e187c510b21fec40d849f05ba1fb4239844f08ee2adc5558515217d191608b812b1e0104ce09987f110561624323905682a71a0483a41338fe220ac1a1813328c20c1c12a85890b26252c53a830512160c1c17c894b0c8a054c2c48593099a1a0487441538662511c45188a510061fec8f48153022e24ec49190f905720d6449e4e618d02047c97c4a758d023982099c3430fe20954124876514ea1ac40998fa728da0aac95085650ac618f44e180d51ef151b635885650ac651d44e44fa782660d0c2c987f1049209541198a750d621914198947b055608441bf881f0f9e03ac19885690aca158c3af876b0eae02a4a36863d01aa319c39c84fd03923e9c507547b81d60cc43af8757015203041b48a150e72082c08b84fd035e1f343fe91e98d020b72099c3430fe220ac1248a750c8a0cc43ab8133127e242c17f893b0d3251eca3f820d042a248c8f48946a8ff0dfc40d88a70d021adaa3dd47b042a13744a3547d81320a72099c6b106621d940a8830d127e08441bf881b0f8a1ff408f82d5056e0bdc099814d02ae131c4a1547b86fe206c453944789761a0435f53f983de06fc32d829c94eb095412486450c8e16242c983310eae1d949fc94470db60c2c53a89c90556270c069833128f60824077547b89764b8c26d89d0a88f1d9454b82ab14d64a86a36944694eb09542c4859306621d5c3b286db060212ec950821106fe4b8c40d87c5284604dc09a8a7509a629e2a03c219044e2872950ca71026a4a84a0382090432089c50a8a9328f3045ca26d24b0a8d4a86198875f0eae02a40608369142a1ce4105811709fa4a829fcc7570eca252c36d83010616242c25d893f289a24ea7b9c547023e492a52fc35b059120ae3f88343066220ac2ca85930c8616243b287570dba2ad452f864312921a040428e3894bf019481082370c86297c7b9868120993dce014806f0f6a20b48de4a5f8eae297c54a9465129138160ab81df034d297e3bf821106fe206c3fe8807114e4e6c53d868105ba0b5c0aa82b72586459c552482b8fe2190c2c98595068615d412482551ee60dec1c28307156a4fe4a0382b50fee222c41586811f3e) (ReplayFast.packedGroup 6 0x249c4b285472932045c1a8886d10de51342b888410f9607940ef8137085a069c0128466a9cf0bf436e54e5928e110c4a04467809a4f6c2338068a90725ac4ba81352905538e33f87730f861f1c45088ab29031c3c3a586b8a5532ad453d8a1f026a520410592a8a9c3004495e54df8cfe2acaa6ec7570eca0c1c36e54db92965366154895ea9af24eca6ac2a9129d534e4ad82a9128d20d641a9132822b1b9c08a538f826a1dec8c5938f0c9253463e388ab01694bde557878525ee533e50f8219250953363bb850b0a85532e289854ca99307ac27b54c7889e127a45fc8bf062953162668ab4a987143c1a7918ea933084ca4c54c189b61b6a811c7cd204552fe09590d2a97b051c2325305844e1d5c06a930501d93a260ef8e88a97704d487c526d841e0d0493654b989f213cc0ca91f6a96f134491b526f8f0a49bc41154b58efa52baa59c4c90a161ae49ff94b191422292a57c21325c152b63c08546a95704d40ab54a98f0214faa53c51509f1529634086b8a94748dc1ef4a6f866629baa50c34714214e7e54989c904264e7aa4fc34725c54e7e4e48a9314e22a3454b878108864e7a970d39b099e4b82a4ec7cd20462522065c58f019527764e489c30556274a4ecc9dd05520ab44ec49dd93ce0a9c4ee53f78c8a081a5e1d3f71785526e05f8144a9331e043258546a723151c438886d100e21042169391153d525e4e88305152552561dc863ca927110c8c554918e161c1c838547d868e463a61ac569186951c6549946d855629a2a30c19b03261192a2fc2bb06cd056e0ad91550d715176047855d04c9514e0a682f4a7f3134c37153eda38a1a329c8d39b14e54b6615c893ca267167c89952a383da12da92ac2b706fe0cc41954d59a8e251ba3dec7bd1ab14696106834f115d3a86a3084f897b74afc55b415d89922ad20acc15d03b205623f8c185024248b22cac1df03550d0e15b82d8853722cc38741af8a1e4b6492a934e8267143c96c91a5035d039691b91ab0539032e1a1813301960a6c3f88757255a51941c887650b2a164c2c4803504961b740728bdb0aca3a849c88e570eca1d5c36e863b0d02443a072c757232a07bca3283910aca158c07293f9013618f421d83cf077227f403947f182661fc4065829b010a4a8a9c8c271014a1072951c5890b261d943ab86dd1cae4eec34089aa9d433a8414390588fe30d0c09980cb0fe20a6a950c9ab235f0ab44c147f1810a1fc27c9c1c906d11fc62ca859304961f34322863b0aca1d7c3b287f103fa0a6406b82f526f646bc0e48403187e36d495183628fe31db43b5864500624fe4028863b0ad215943af829d0132196c8d780210392100c8f684f68537032c09983430eae0a6c3f8919503da40845ed85650ac61db43b282971f264e428f4c67f13593e4e18d945d04e12f6e5ed8ea904f23e627bdc6811caf3aac14390768fe30cc43f84bdb850e09ec74047f181d61f34810863b0b2a16241ef83e5246e12ec26893bb28a613f4211429b819604cc1a1829b0bb21d5c8ca821b28ca00ec062801b002e0884a2887650b261b7481081ed0ace158c3b687f123ca0b241ad8bdb123a26b44d589330cfe045c7824bdb85523ca4405c925022e24323f8c757232a086ca32803b018a026c2ca84190aca44dc3b285930dba40840f5839101520cc42b3875f0c7608f49f6832f06ce14641f284bb27761fc48878933134a2f6c4cf47f1a0b209ec7c9429b819604cc1a185d90b2a40841ef83e50536135c91b863b086e3de43e6cf7b055a0aa44a9429b8b2a0f9425d902107be01843b287570b261b7405483310ace15942b1876d0ebe4eec14d863d1ef610dc3f880ef254208240f6821923ca0da415b87cd0e710a6e25d80a906621d7c3ab863b047a0a5c14d8e57246e1ce426884fd039247a41b0945301de08240f5832f056e1f34574880b1695514e4c0918f13494eee88c90590c86415a9b7c09728d946be9bd81c9083144de62283590cb5032e12a80ca9f4f146439c49e993d2132c5884f1d83360cba633d1af00dd30ce06b947c8b7b16746ac91370b79239626d84dd06190d7e3bf82111f4d032e2ca858907ca0d7c1a1945f06860d7c0758249007602a409980cb11ca12ec3f88593066215a42b285630ebe1dac3ab87651e3a18f495080d501de319c10481ed043e086439c87cd26de0c32472c4bb09c213543f885890b2616542b2856301d60f7c054919304920c0461988e528a530ce198875f0eae082410c83690e7213f461991e993ce463c5024c339866047c0ab87c30f8a1f2c40d81af1486208c52d50d38d02047c2668f3a986704dc09a8ae690c7218c505c4cd09922812431cb4b0996282a405d1e9023e04d4619435f81960d0c2c4859502660cc41ef83e5075612ec1af84db09ba134448e89ab132e04dc34b91e9094221843ff435fa1a60e142ca858907ca12ec1ef83ab0eae092411992ad05f20c1c1af83b9123a26944d5899712d604dc34b93bb0942045c431893310160d6487c82b912e90d7e2b485670aca158c3b6876b0c7a191447284ab0946081c91a835f134a26ac48e896b135a084ca47435f86be0d6c09582c5021d523e34c9122a91b0a1c7395463823e51563408f2ca1a716542c483e50b26158c7bd824928c6434c10e854b28a9518e25d8331134a26048c784fd187e))))) (q (q (q (ReplayFast.packedGroup 6 0x18d431c863b01961d944a58941121654bca09893b0cbe130c4a1465f8d32110c3c0893f042a250ca568871114e04ec33d86b8875f069431a863901961d941d7865f01a610a422d953513a9197e264894a875f06941d686350c7218ec0658765075e034c214865f0886116c4e5465f875a06941d780cb0eca18e431a842901a6116c4e492e301a61d9431c86350852116c2dcd2bb068e26c222dc085043e116c953442991d615cc0a183a1073a12e21d7c7810c6a18e431d80cb0eca252c4a0890b2a5e110c04384d72826477449d866b0d3224fc10a94ad10e2229c05a85b5042a18ec4a084430ebe1d5c97191230662253439d873d08220f920d2c4cb034a0ebc2dc92730f0218ec3ea80d30852110c04280ef0432197a3eac3af24e6084c31d89410886239a2dcc4cb0b7117b60f680ee8b730eb40d283af0bda16e432386490bc2135404283e51b72439a2f6c63b1282110c3ea45b984261e042dc85ec8fb70e841ce84b08bdb29c497180850bd91f561d782130f0216e449d43af819608f418082af8bc24e3412e41a5842605443c083ad0c760ebc15792731ab21f543248443118e2a344a08a9f14e6019406980b501de22ac456821910ea1f1c4108a171ee2055c0d288228fab05441578d59075e10a6939821311cd0abe2658623051e18ec1d784930852034c3c08085055e110c0778a73043204d432fd24b142d0abe10983af0f020abc53e85b9826a3dca157c213295a21c44538623051e18ec1d683af092610a404285b90f020abc42c85ed295e4c9405a45ed8662034c3af876b11de528453782190c4e0c6413480e7017a44822dcc3ad075e16de0a8830c855f05443c082af14e24e7c3f7938f162a02d2214c2130f0214ac4a5894112761a64a4984cf08860dbc09a94ad295e5134438886d045a20d40258027114e210443e842900d202d435c865f0bda233c3d685b90b6e1f521d7c23d02a20eb40658765075e4ccca298877053235643ed808522650ebe11e8151075a18d431c863b01961d7c3b283af1ab21f6c069808511321fd422180ef01d623cc0f58c4528ce4bda3fac7810fea4aee04280d3043244ce72e80e68feb084c3fa81371ee51fd6547949f14311f6e10987810c76252c4a084430fb64b8c95d89428fb7084ca568871114e1e0454d8a8e875f08f431a86390c76032c3b2814d05ee0ebc3d9c0850ae3397407544a1874219dc2b943af929625042678443127e54bc97182bd066624f21d6c757255a18c431a86390c76032ca9b8571075a4e8410d83af13a223d450e85e129ba1a1409581190c423ca21d7d3ab0eae4ab43c0890b060e1d5c3b283af097644f21d7d33524e64e841048f72875b51042b8863b2a6e4cd43ab92ad06f60a3c3c087b3154e275454f946f14fa04dc109869b0a8e21c442e880709420ebc1d687db27591ece3c085710c7654dc99a8757255a0dec31a8639051e032c31182af0fde1fd489487b32582272c4e288eb139a130c899867b0cfe04ec4eb8871238a52b410789b0a58335641099273258251340138069008e01340259390a66b0be499a9541847a21da2b8c571060e54fe3ab876509aa44f62f086e28ae315c43b2913d0c7654dc3ab92ad13aa2ac453e953d8f0204d426582131ee515c631d85712a6f510422192ab128115c62b89441a556251a2b8c765227a4aac3ab92ad0ae2242a8c5d4af23164c9c05a48eb91d615ca479c8f30ae523d647a8572a27b0be4a20413b8d3604ec3af876510ba201ca9b445b8eda1d9426b91dd227a4f0422d8097007246da97bc2bd06554aeea788871114e133c09b92c305a65132925c4cb04260464925921e97ff4aec97b4a9b899604dc5ff92c308f65132463c2130f0219242218a9f118e2a6aa9dc11f024226c2a9cd121096d54de24f9357089a0adc33c5535899a13244e855338cd61a3a35fc4db23691aee35f87470d7554c626891b4aa5f23442b9550baa162b4aa8bc2232a2d54b60c88464aa570c2ca94c4e10dc5549e3cf8271013a4a9aa92c0e1040d545633f877d2a29548e107892aaa43146427c51338efa1a6435c88ab114621d442388030a8e076c0ec842d22660b92a8fc8710d022f9aa8dc2b90d320b5ca8f87f903be546aa8fc2d70ff21fec40688a5062e1d1435b48bf857222faa8ec68302421242a8dc80321f1546604180eaaa2f13742aa55158a7e544e438886f114e228435c874b1d2d52f625b94bd0961544604e8270a6e34dc41714be78d322f9aa87c6e7030e543638887d10355542e33e8ad0a9ef1a0c7a248b3a9ee22caa58c77329621afaa84c34d115d541e45388a1290319fca4055058692463a2e8c5d129d5540e10991230cfa1d2c913550192fe0a9c4ad54ff921a0a9c48954fd8a3a4a3aa7dc74b0e1952c6a588716a9f3508435c54f78d324f4aa7ac2f90d721a6448754f3957a0ae456154f1899e1df42a34dad826a36b2a77c4d10aa953b69258540a9d7186c32a53ff829a0bda065c0cb0ba2195430d80caa6334c649ff54e98276127a0d7c351035d530639b88b0835f19fc0d754998eae1d94a6047518d320dbc3ab862315e2471457f8b4d05721ba43b986eb8ea243e214dc7570c462bc48e2897313521ba49e9867f053515c6291893a88cf0dbc37541a78f02188c0d3893512da045c09a84cb2899069e3c08523099e) (ReplayFast.packedGroup 6 0x499c26582132576433c50852bb8eae116c112838f0ef60cc4539526782a2287453c95351395495691086baa43b0d5490e45958b2a055a90ec50f0cfe453ea89854290ab13349d3849110aa216a614c1a5229e1d7c4158c2914ce2a46266877b023e1a0496192f911560844109820b10c22a4c7b193a7089a113c54885171b69299e53382ab151d47c654c82ab14d9448e54082ab14c530a622d81a51852453ca38815101961d5c347912322ab29d40955123834a448c415514f88b644ce3ab8c1ea24713448694c2988b606943ab8c1f18523de67b18c77a592116a507c2ab141d30a62658781034a1d5c22d8c1f243e21c4453882b01961a3c61486810c921aea614c19d02a204ac08b9454983f0be4a324bff8c6e31da22dc1a50eae18fc81192ad1216116c9d083070d7e086c1c594d306621e04265892314e7143447bc11911eb487c43787cb1852077c92544d3802608d222dc1a50eae18fc81192ad1216536c3bd84cd08b60e448e382f90662535c09a8a7288b70694a6d87570c7e408c956890b0eca534c22d856d0ade18f447a94d705f2134c8ca84e303da086c179866d297d23d631f9023255a242c10984cd10ef1dec86744d3829a0be41798677077233ca22dc1a50eae18fc81192ad1216534c10994db099a1dec269845b24e623d4a6b445b834a1d5c31f9023255a242c065876505f246541c581ed08b60bca269c1a529b61d5c31f9023255a54d4a69877b0426134c86794d689a706943ab863f2046032c3b2814d05f20bcc1c5845b8662536c31f90232a06253452f81010d1e047c1d6c6811e0906960d28f7908b623bc3188c1f0c624eac54a8aaf0f0a0eb455280d3026e492c50f821917fd0eb631880d30eca21dc1d689d314f604d447b84d328f523de9d58a9510ee274c55787852496533a22dc631034a3de4069845b11ee4a5c4e948f78c622ad45529133026e12fc34b82130efa23ca22dcf7901a6032c31881a511ee479c891845b13a5448e31881a51ef2032c47b91e70c6a1d94891913391de2aba891cab50efa084c26683af14f6433e09a88f49ef318c40d289489ee7144c5554f33943e0d3c55b4d779156228c4238803085a20d41724d598a3e1cf260fc85913a5239e0a688e719e5197e799846b1e3d06960d288ef0cbd29d62909268919f1db43b5946a8cbf233c53a865e962b0d2454fc355142929d60a881a5119e032c31c86352a5e18c43ab876509b6178436d8685023e1884907948694df455468448cf834a23bc46749cb826a1a6410588f291df02148cc48cf834a1d5c46784bb11de487448548ef9296133446748eb897646d2467c1a50eae233c91c890a919f233c4a588eb11de250a2dcc2110b7123be09b8783042229ba475c8cf0eca032c31c86352a5e069426888eb127604d43ab8211241e1534491851f02322534684834f24ce22ba467c8cf127e0694065875f0eae1d9499a83910452471c939894b0ef6272c4778649236a154c62f893b016a22ac4518861100643e415b8679089a4e9c4a148ef84521d5c4774a738d3223cc08f868104161ae449188a515e21fec63e893c8277229c09d867b258523be47792910d1929be34b88f2939718d431c952e91eb1a64479c11f0d0253e2477c151241e04aca3148cf919e24fa475c23d029a457c473c67705ed233ea9881a4918f08fc0314429826a084ca3c43ad847a0c04a2941a5875a18d431c80cb0eae1d940d28a9311ea1e0c60f80d3010a10a42f0885910fa274453c88c709761b6c33584c1154617b425a48c7826a084406980ef280e16e608b834709cd10a60d283ad1526307c04280d308523de44e84429834a2ac41d68a93183e02140698783019618e431a88f50ebe1d940a884291ab2231c32480ef01d607ac0f680b90fea16e453c48c781960eb40d28a93183e10a46bb81511ab22ac404280d30c7218d447a875f0eca03bc07581ed0fea29e406980ef03d603ac3c180b90b7216d432183e5082a433a3fac23d05ee226415e8c448fab0af417b4429834a2ac41d68a93183e02140698783019618e431a88f50ebe1d941d78a790852192407780eb03d602e426685b98d3204d4108914f016a08dc45188ad257a200c410925505c516de01c8128885306941d68a93183e054404280d3085203bc10c9407023204ac77c4429834a1d9406586390c6a23d41d68a93183e16dc1d7c085047a053444c82f7057a311407541a5875a032c0d283af0852197c3ea85b90fea216618587570eca21623fac6350c7223ac4e685e1010a21f44e284bd042a52b4438887910421fd409d487d847a0c0412e45b98eae1d942dc89c890b31784a94465f8eae1d9448585b98bc254aa214c3af034a1e041d686350c72032c3ab87650b72034c3ea84290cbe085443b88590bc2135440f86db10ea1a142a2850b13ad21de0a18081061613648f848598eae1d942f084d50db61fd634287ed13ad197e22d89c88b73242c185953e875f06941d683af0cbe034c3ea85b90fea275453a8f788feb034c261929713991f56069863b088602147bc89ca8b73032c31c86350cbe1f543fa85b9042a52b443880d30f02021442c8f7913a9216645386990d7219ec09d8f79139916e63fa865f01a6032c04285b91ef227122dcc765282616e497147f58cbe034c94b89c88fab034c94b88ea8cbf)) (q (ReplayFast.packedGroup 6 0x1a34341811f12964f240e387ee962b098c5108119003a028c55a91c7034a29ac095894b279239643f78683250e2ae23f7c229034a18ac9c183911db20a441248ed084c7007413192d101461d5c3f74a778ada15bc31e47ef94ea25223e8c62d0c56032ca974263962a007413192bf1245098e58a801d257e098c3f7830d0416047c09580cb099a24fc3bf8f230d020d1c3e8918b27a23bc427e85070cd60d849dc8a769e471a3c340918a8fdf098c58a801d257e082c08f87ef0c5a18ac0d280cb0ebe1d5c266893f0efe4bdc1bf881b103e1f143e7815703be04dc0d584fd0a0e2514a97894308ae18749dc83610e7d2c5600e82630fde18b431581a501961d7c58a4bdb8a2613da58ac3690256047c34686811e263c14545830d24422c5447c47ef81462a5450f8949099a16545ed47d184220d1c2dc837f03be4cec40f4595823208441a78511115e206c40f830f8f8a1f3c2ca42b583561f4474b4263803a4a1c00e82292552510431591c707220dec05181a50256047c346868106ce501c18793c927063b6415a87ef2286475c791840d1ce603ac131824f05223b42a20c4bb0aa9501e00e8681023e0e4417c8923129a082c3b9893b27a304d434c94f8a553028c00e8391238e133417c92a8916f085428588b710f220843f64a738f0a29ca9cfc1ed096901c60608525277e06340c5807122814e4e06085250c3a195421183d701d54c16292861d187d4bde50983310c561d7c9109225068e23b2509c3470666284a960c347257714348c7528586620cf49108a80a4ef0d8c5459040a4430af490ec32927260caa8c5c12b023e3c128aac19704e1007600e914981961eca12dc77704b5448e3bb81170a1e23d2533c1fd01dd03b60fe80ec91f323e42b9401d814606940658a67128e252c3be890b099e252449f801d12761a642ef845b129a3186435867f18c13d8e10994f124423d8a468d4c3129900764689225099e1df4109811f0d024be44a18a73124600748c784ff1af6251200ec3310666007449e4a73868e29ca874ca63066629927bcc213291653c200ec62b0ebe063c18c832b04e20af400e4f63899e1df48c54a6983d60e3a00ec01d2449299e3ab8a67238a48f457883311ec629a44ea4f638eae299c91e8331238a251c48595031299299e4a58a67128d3afe288950c94cf1d5c533838b066231dc3be892314e6242a533ca6718ef54d44ea84cb1561299e4a582f9128e1df453389b114222a4610990ce94cf1df453389c52a3e487a533c4290efa028c53392b90dd629ea533ca7f0dd704d4925445b8c3a1952214c7730851028e3ab845b034a028c375923921d1116e0d286eb014643a442c81a50dd651c40d286eb08b6028c9e8932b034a1bac415868109921e0405190e927a2116c0658f63243e21c44538c771522087c5334c7785fe2a4635c869922a9299e0a092e502ed1bae22d87570dd629d4375845b257e116c0518757275618fc0658aa1255a26c44ea812b0d1a1a0409092ba8dd7116c051875728ca4eac1bd86230dd647145788c1f255a525c4e289d713aa271c29587812a6a0dbc34c86810dd23afa375c45b01461d5ca3293ab044a0e3c198837b0dd60d6c9569497136227543f889c68dd70dec95694971362275c4ea87812a6a10a6107921c814710a40518757036e116a214cc77034a10a47b186eb28e11f8e0c2833d23a11bae3c081a50852028c9258135026e455453383012a7d10a605193ab08b506de26d93ae817b1a0c16e40b78eda1dac07380bd036e02dc8a4425b8426132c08f850b0fc5028e22d863f034a1bac2b6856f0c7a035405182270fd1028e0d2825b0c7e1bac2b6856f0c7a116ca389277034a096c4158f7922aa3d8c267877b08b61bac2b6863f0ade18f406a875f14e62a44198833d14ce448c1dc82bd014610ea12dc1a50dd615b431f856f0c7a116c11291f108521d5c22d9465034a307c53e82250dd615b431f856f0c7a03540a88a21022e4a14077812b04b64c147945285826a2ac4933c781249510a622d81a50dd615b431f856f0c7a089421491f181aa4a12214c45b08524afc3ab845b0ef608941c78331183e499c2678a73258110a622d822508521d5c2a9838f28ca184462f92f69853082c9cf44298eae116c112838f0662307c614822508522aca614c77b2a06499a375c45b034a1d5c61486eb105645547bc947114ea0694375882b185245547bc947108b63d8ca0392bf23e1501e0d28f7928e21a6409a845b0eae082c3bd93910cfa4e7e08c94f89ef306947bc938f899e084c09a877b0a46045c32494d102ad455653082ab14e11bae22d86eb257e1d5c22d938f01961a2c55c863f15421bac0a88683023e455495d538f8dd61d5c22d8a75271d4e4625d93aea71f1bac22d92bf01961a2c97bc0cb0c7e2a840a8811f02561a0495dcf450c8e3cb2550c5f10c4110a696084cf0ef64aec53f938f0852019422180ef01aa2a82960c4cf14224e3c2918065088603bc06a8a16a577133c10992278ef64872375c75708b608941c78331185206940658623257647145788689058a1bac534cab115722a2434186e9244d1bae3bd92c114d22a1453c8ab329be0dc415c86e9026a1a6466886eaa583132c1099503219e29fa95dc75708b608941c7833125762ac45108781099629ca95dc77b1852) (q (ReplayFast.packedGroup 6 0x1a34a7b41818192060443b85ed0c6218ec59385310ea24cd45744751826a1d4243bd2ab10ed1fc63b987f090ef06040648877250e18c44d248778c6221060658aa1003a047c09586810d1a3d1472e948c8feb133447947f18416133408c87ef8cfa4f4214dc13513960a6c49490f90d02047c40287fb18f9060695581808fa312ec28f8c4e8537272c15c89288303007499a80c90c761d5c0c0920f0eae48f419891c50ef6262c4b489a90a621a64302829a83034cd406487d111d64cd400e81810d32471c19882290ef61d5c3f787f106b624a4340811f280631f23f8c69906621dec49b867f0d72229445091c1269d1fbe105887683031dec3ab89270416045c34092f90302259a3e8c77b12d224c4375c20b099a433a2f6c757241d0606268818088b700ec32d442d86964aea16dc3d508310b6616c828504ee3e6216ccf8f04f640fa064c0c9010a03240658570835f492c0ef81ae834b21bc4508871114e0d4c0d242af81a603bc07581ed0fe906be08c922c834b1814a4040c98c6206944d581a50c62247416c81a50c620074064896b1302133c109877d02260d1440d882281930b643be81a5019218c43ab9195043625ac3758932834b032400e8757034a46bc8ca9335043624d448f896d026a499a0d2c01d055a032431d8757034a244c48a91950716110c10d8909066206bc490835b034f1fc448841a5834a007415680c90c76069c4bc896308863d8a0d3c1a5034e00720d2c01d0c761d9499a823d055d032631880c913561df406482db0c6224744b58213099e433a089c1350d32044a064c2db0a7618c431d80c9221e247ca9e896c81931e0400e82ad05b6069431d828f0c46116c489896311aa25e446b8213099e04d4a49844329e24b84a26804b10e221b401388070276210403490f9106a10b43d680f50191116e3c0801d05b6069431d81a7122a110c264890f0d320dbc31d89150a561d7c3ab862308b6245c09d884310e221fc2a3853f03b6082410784fd08560e3c48483e709d24714750891888b7243c34c863b122a0a3c311849306861a04a7a4343915621d42a381db03b235da0d3c4cf04261e0431d81a70886433c4b241a7899e084c31d94f10a4621c4453868101461aec4b78643238a069a16dc631003a4cd495082d98eca4cd411e86310c760074157891d0c6200743be87650426133c4c083451046206c3fe82d9132e1a5c09b88f285b3053417b8681023e0d0a157c77d055a244c4bc8213088653c443887fd114e0abc54d897a855f053417b8681023e0adc16d41a5834a021406591e701a61d94157839b073a14ec27183dc855f0e741d085ed0971069600e80cb034a479c47486310c76238c46988db1196110c29141a58c624cd48f380bd91c60ab446c40a384261ddc265850b0a8621c43fe8353023e02f200ec0a310b20072051c0cb0f66069400e80a30bba0b644a3862d0c5e1d5c3b28d9309b652640f6854d0caa19ac25a84110b5d069606587b30196069400e80a3055e17743ab87651216084c26582d908b61b74342894d0eee142c2a18879104221ac49f445b803a0c0422d81351275116e00e80a30bba096c22d894c85b31f4405142af8bba18b43158307274207b43b287570716537416c82f3275654bc9d0821b03d65374183875707161a141578367048e4e748ed42d98cda1a442b9801f14bd060e15c89c68147007442c80a313a6060c05182d9152a00743ab81b7010a2abc3c288ed14f604d43f748ed803a0c0405182d9003a54fc55281370eae021454a81b7155e1e143f7d24b0fdd0b669d5801c8307028c4a440c7a5ca43ea040c20d068e0dfa00ec081003a1d5c91c4081803a060c53582d91562252c04080c7097623b2063c1a5003a18ac4a588f11442549c54b826311f2031c97d92e306662a22478d2c1152d0b660c1801d05b212ec2648947010223b6a8c85df07ca105432a42d994d60b644a38a9311da4b2450e48ed8efe1a04090820d068e4d1c1bf42d9830629ac34082d911da098c47888f927261df43af8757162a0cc449d86990d7222ac43a8f7109fa4bba58ac82308b6206c2da88a70d7523e6964894c91e329ac0c1862d0c560074065876502820bfc17988f127261f44336930491e31a3447c82bd24ed23b6964893e85b300740c18a6b034a032c340877d0ebe1d5c58a82d911da284450a8a230d321ae445588ad10ea20847b8882309fa0cc497748ed8d021df42868be7243d0b66340862d0c561d7c3b2814105fe4a341798149056e0b644768a150ae64bdc336910b06c2410216cc6810efa1434090921f28fa21c447887fd0ae64a1416c4be7a8fa21c45f38a70962b098c2148a1494d7060c9e6801c830700740518ab5155e252404081830fdf4cac50f42638a1654120c1c757255a2a5426492c0803b098c05189d3003a06943f7890b03064b444d84183844e18ac9c193c909fa27543af818293872e6ca3f4183939208343bf81210d020d1c1bf881b103e1ff43e782d90fc6474415b89c703060cba3f7c2630146274c00e92d1003a098c4ea8a6b0146274c9e28391238e4f2462f89b1034a270c09581210d021fba535c90b04c7098c0518ab5003a29ac4a5822728822c549688a20962b2c5454b47a9830e1ea258ac595257e2ae2535c26301462ad40d28a6b003a471c58a91c51572) (ReplayFast.packedGroup 6 0x1d5c3118933135a086c578919512ea0be43749483214225aa0d2c7570eca0be415e919503da0bca0c0c181238a02dc00e81a514560d4408b81a9157a04d44ad91c306b653cc87c836d91a620120d4c0b7034a1d5c60f895a834b06048e280b704261df426782af034a433c51241a5830202dc1578757183e47144924181816e01c40c081a5075e18bc3ab862303522b745158ad50ee62bc42988ac306da1ba42738abd29e636b20d4c0b703021d5c112838f06621df426781a909cf44cc0c043af8eae08941c7833115b2540c56f41a5830244cc05b81a500390abe064801c835f133c89141a581922b743f88abc830302dc00e895b01462582064c77d030101c605b80c9055e4afc05b81af003a0aa41568acf15a20abc06481a500e228a2171c27b1d0d01c610c82ad055223ec8f8807115920cc42218f78834b007415682a9016e06bc56881a5159d06be15780b701920074154875723864714198835b035e28bc5628c1f157e04d415c87c30976499c9d78ada835f0abc05b80c9257e0abc05b80c923860cc43ab91c5003a0aa460f84cd0ef606bc5158a91144906be3bd820b035e046455e868127a10abe05b801d055218fc0658aa1055e2b8430280b715c2032c341868d023e4b947a242af85c6007415480b7055a1d5c06482af15a649a453a84fd0a26542c5148acd04160d5c08c91de85c70abc05b80c90eae4e44171430f8bf609ba171c2af238e0cc43ab80b7019251943bd80cb0c7e2a8400e82a924d229d427e91b518be307c1718ac1139628c2171c6050cfe435432494b0855f02dc064801d05520ab41578acf15a6021415482ad0ef603ac0608a2906ae06ba157c4cd0eae03243bd801d05520abc56e8c1f157a1a6409a867f0d72228c40182e329e62bc46148a2a855f03243ab801d044a0e3c198877b0552307c0d4c2132a06433c56040c9803a0aa431f902329b60324a6991c707220cc417c894f035247141ad892512a20ae426687c283530074154863f20460324a69839105f2253c09a8699238e1dec4b0867f0352133435c41a992c21814198875f1146229440188a105c64d3c38782b7057213f4373895112b2066c1978ea10bf64c7a064c01d055218fc81180c9238a24940d2c77b0303133c109850d035e046490f924b050621bc0ef87cb035103262678213003a0aa44b080c90ef60074154875f244e249444e89590a0206942a140c9803a0aa44b084cf04261dec4aa8443034a52b205bc6310192060405b8a0511de247205bc181016e032400e82ad13ca23bc4894181861e0ebc95f83af030202dc0648631003a032c5a58b0f010a1dfc318890523ce18d43b28a0b0422034c07782af04322ba452d81350696046427343af861e060405b80c90c6226ac1d789a48923005c06d92bc875f00743188757075e1dfc26682110a3e483c499854d06960464268837f132e206c09b9248875f18c44c0430f861e23bc1878757241e18c40c0884113550c3e0c080b7019218c431a801d01961d945a58905169a2c3c3b991e7069a08444d2837f1036229c3b98a0b0cfa51fc961869916760ebc574418183020c3c95f80cb061e007415680b7019223f48f38b110c6a1d94266877b01a6021415780ef15c60824867430f816e007415691af019225fc0c08757061e483c495430f803a0ab426680cb0c6202f48f3877b0eca082c08c830f28e619ec33693d125f2258c4bd823d27fd0c3e00e82ad0c62032c05e91e70c76147c08c820b099a1dec3ab830f0a9a16d4268897b0d2e04dc233d4210d790c3e3ab851f0a9a13444bd929103d604644bc830f0c92119c4be8507089e3cf4a0690dc88cf4a440f5851f0ebe04c427c866b080e502c690430f92f60464187897d0a0e113c793940d21950c3e3af862302624d4c27c844d08ba0f9c20393a721e6217c1ef884524e106060c0830f0432034c3f4430f803a02dc1568181019217b44bf4181816e060400e80c9055a23bc5888a411626082c1ab84cd023219f4288934f11720c3c45d4181803a0ab405b80c9235e25fc4c2892b04160d5c26681190cfa14449a788b91176215c3e78491035611340c2818712e225f428993b8816f03243188757016e06043e888010fa21d5c0c080b70192119c53a8a06900329d45024467803a06048e28757247a1f441988af1016e032431d862314ea1dec4f8943d1412278429893350c0a1ba423389de8fa302dc3e8863112391f463ab8181247a0cc457891c5016e18ec00e8623123e24544908911266a1dec29886050cfe1ba4487846791661c3a0c0c0cb03021d5c3e89464830302dc318891d016e032431d801d0196188c48f89091236245499a877b238e0e44298890f06621a640c0835b1222119c48c8515189e12ec340812118fa2004a7a41818c622a844908605123e248433f890902561a340908f44816f18c40648181016e2d2c1c880cb13561f4672e825522c902de0c080c90eae1f4443b8a7501a61d5c91e821b15e247143118907169e2c0499a87750dd22bac9af8b3d010a02da43bc757019618c48e28aa115e200744d78977266a18144b682b90d1a047c341903326d23d123e8d2ab003a060406480cb134e24d48e39335066225b443b835b12ee0ae43e887c3822e04d410581570f86234e3fd82d490ef24d408b8631154226bc30289af0256)))) (q (q (ReplayFast.packedGroup 6 0x232e3bf837e917f128c1ef48b38b520f1243bcce11e51217e84686432115211642286490c863952422ce530c8e397a421c0d508750dbe1b78af5067a290a420c77d0efe2c3a409d0cd0c92191c87348018d2e1a6457347ef842a083c10989b284eb17ec13a47d78f0223d23e8c2270aa110ae2b1842a8f53005c0078243028a018a3a8d0411de20b4480e4713a3ca097215fc149057d1a4e3ed95388c7b0ccc1a38349147d17b60f68a6689d327941058a4089cf04dc2dc4133841e04ca215c5650c790ebe2bf8c1886e30d1c1998a2686df0d1c1998a3a834f1db43af876b0eae069a1a1c66d23a50c5604b8095040d0c3e01e80c4856b1db43b5829705324fda130c76d0ed60c3ca88916e83b717ec138413b87be0f9426b83c4817b0284103407180e21d5c91c80bc818f135c9b240bd803a031c3ab8071255a45243e68765282602f415689ab12d6269426482ad134a0d14411881b114e1a643be94a4817b032c00e80c70eae01c495691490f9a02f48f38765282618ec1478261235e25e44b1897f09921a641b784430a621df43af8623056a04ec421887110fe52b4a5481db041e13f4215892b07ce13a4947897c856b1a64221877d0c460d0ca524261818e1d5c03892ad229226020d3c5ab048d060626b91a0818f01c4a8b92b90c621d5c03892ad003a452414d862f01961d940c0928d010e177c063823509ae010ca514181830218b431880cb010e177c12e81a5848e0626007823483030bfc3188757255a06240c0895a83130bfc3188757255a00741539501130a258c1a9867f0d321df42ef86550c0652ca0c0c953042a2584a47894e822b07ac98a40ed8206049a00fc01f05824892038d14900e1033600d812881930af418640b789961652051c1ed01d901c605b801d019601c4a7f80c90552247c465891d244a033405192871235028e8e2890906a2187405181a6819b0324038801d0552247431789150a62032c4659225123e0dc405b94ff0c4624843b981811212033448d87d7121e1a648da88b10976144ca3f81151231060649087730c5e245429883710eae188c57892eb12220cc42f686e904c2243c34c88be819b01c400e80c9123e1dcc154891d0196232c91280b729fe083c0668911034a523c48740cd8a1e4b5c1d78813050e1f3c93640c9816e01c448640a38ebe1d5c1ad873b25d219b40f591fc80e302dc03880c9014606044d5862f056a0dc44c780cd03120c549688934862b1f5c4b681350a62082c08b91b5116212ec289815713421ea43e041898196032405b80a30302007415a8071135623a491289af0c5e263c3ab86231956269c3bb84e7126a2bc49758977066217b4374826112da4d7c09a82b913320c546bd8813134206249b344e7819202dc0518181003a26bc4d3877706ae143c26588f6875f0d5c96b86930e250ad605b80c9014606044af40a3803a032c3af87570f9a0a6c15a82a7130a23643b99225014625fc968892b06ae082c08c85110cfa543c4be85130aa607ac27b8457089a21544bd40a3803a0a9c0518984856b00743e6829b12a625841a6950312b64b4449284cd0b29032600e80b701924ae43e6429b92be0a9c4c140c9819201c495c89aa8353132c28694ec81934a1c0644181819206041c882f9238e0cc4114855529de22f425d88b10c0613f428981a91336268c340811f089e21520d4c7730cfe1c5c45c88a728fe4b0c34c8966830301c400e8181135a19fc3b980b70eae21040ce8af103520c3c4ba868d04c231ea0c0c0c900e202dc0c0895d25a20a6c49242af822e082c3b987ee8537045c10591c7066208a42ef8555097622c432a86030a260a6c09a815729c6258214dcac1056a2aea0c0c0c905f20e42064d149055e18bc31583af030202dc064898b0a6203348e2801d1262082c1b8811706a20a6c1ad830f12e609840c284e705f225a409a82b903d2204c18944e781964b9476a429ba38a24c41a8811706e21d7c3ab838b071e0be40f5896905360c3c4b9826105723b5c9b48f8c853725a409a820b065a47f413880a5056e45ec27d94bb133a20240c381e88193133c3be82af075e471400e8181016e139c3a8833106b6032414d89268ea302dc0c083af055e139c267877d0c56471400e80cb0ebe1d5c1c781eb0ea20324493892906760a6a3a8c32d271209c2273d1c5003a032c3b6875f0ed61d5c3b284e7061e0be48ca81ed05e60bd406488cd1252484c130866d0d023e6a273c75706b60be41c542af875e471400e818100e21d5c15791c306620d6c2738a5b15fe307c130818515d20ae4a5d93a50625142606a87e889cf471489984cf0efa084c86780c914650abe4d291c5055e24ca1d7c4e7075e45243a842b58dce14240c382b48ea318bc4c585310196237491289a90ee600743ab862306a619fc2f689690d321d44578897305724f4c3e1c7f905ad1d463f889308bdb1d5c17c81a50bd9139e1d780710eae26941128c1f15d221043a8853123e22c9a1d7c2af030201c41d784e7237e1f0c96483668f8701c41d784e7237e0cc43ab84cf0efa084c57891332a06433c51a470f8cfe1df48a744e7899e1df4109801d0eae139c2f682f90146433c4b745eda32a0e2c10d836689cf1d5c57880a3126d0ebe267877d042614ac3ab81a9044a0e3c1988c1f2a06433c57741a986e2) (q (ReplayFast.packedGroup 6 0x17a40488ddb082a2f7222ac0051a7e101422a8dcb000a34fc020839b0a6214bc2958b4307fa0fec1fa89f3163244845968dbd08d236bc22b892787360e9c4934b2d9bb6001469f85310a5e14ac1e98dd50c820f541e38445172e357c4248a4f905e4f6a4f9cddb1b96001469f804119a20f4c6ea864109ba334425d81110e9e14c40ee81e70e92293c991920f13e61e44a7c8b2c949f03b409480ff09ee04c43a9875f0ca2293c2888b2e99a315347508dab0a9e1d4c07694c89687372c0028d3f00822d0c6688dbd1d4236ac07684691b5d33465a185310a5a14bc66890a189a22c5a668c4551bb6001469f83d31baa19045a1852d0a5e13446688b34968711546ed8dcb000a34fc298852d0a5e14ac5998b2107f242841e98dd50c8219545a150a1808236f42348daf020646dc902508d8f2a1532668c7952361214e5cb87b19abe01341d94455800a101c69f40058a6214b4297852b007e42345ee90a11baa15ec3d88b97195e19242228849109620bc8a38853104e0e94001800522760fb46af8d7d073a015c04d8021020604046d78cd10cca1152850c2590f622e5a846c7b1172e00b4298852b088e212c12c8827268637523d8c0290a6214ac3d8806900963124223884b104e481c1268dd48f6314c429587b120bb213422350578f1a0e2a811c01904860b0a80ec5e907e13ede01280689f3309642c492e504ae05f2421c3c91085136626c806e9f1b08549374f89a8121f7a7bcc2250a113cf6342868717fd3cc61bb86a30edd3c9e34a876505ca08dc1514f238c622b42750c2230a9d396e87f82469cab1aa425b4e5386424dd2702c671058919be339866f0edd37ee36993129bf3112c6d6c84d1051364e33486670edd35ee2c9869099d31bcc197470d8dce14143864ce799d2339c1034d77842a2f0a41cc1190982055c41c849e9a431a7c34e85729a13177c9674caba0ba41ac23b904698fb0c0c94c4c7b8d42319e1dc91ad185307f421f4c1f81f245746a14c138c5e2f9e3ca8658978704dc34b877f0706206c3e2885d114e34249d3847b0d7117562e485d4969f1bc4376875d09aa30ec34394bd077e46722eac5d523392d2e3c38738962b0ee49aa4b138e6e0732587c685187501be35084b680db01bc000806c96071e4426d854c960312dc34980bb22252bfe808901508fa3fc257ac5f508052bce2d6876e95df11c424490e2831b04940918379246a081c0c692ca918f01d44634aeb85fe4442574c14102ed2b9e2c5941b0c4129d6335845e86fb2e6c1be4a2f8a4236aa515ca75145e28aa571c521043a2b8626e854e8c97192c7f59015091e3b9a56fc48b1fcd2b762b1856b0c412b6e7f5900708f23b9a402c3490ef250c443541d98be618820ebc1d903ae201256cc75f0ea6194a2e9c75f0ea6171c32945cfa20a3f5a2e2c5cf0b8a46722e3c5c70ba6467256ac90100cd137e11184df15a71e443084ad18bba2b3e3c78658959b0c243474ac9809a190c2bb8bc295130e745444ac58af64d8a561c57f26c5289e0e28a2691ab1df446a48418ef62102560c6f1294d239e35688e6836f1e440db4abf8de253f255ec6ad28a52aee0a392fe854b1be41524a9b86ba4e02544c5a90ae52a163be8542908710144214a759456120c2428eec944b12f426589cc940b3bac7db82d12035277e4628ecd090a11ac79a48cf9d66106a44fc033119d225e51288972429192e3258eed09123b7a325c48d09163fc22a2c89f14090d063c0864b0a8906a6107811903510cd619a8340913f227c4ef4a6b81265012533c46f0902437a52fc48708fe11b47984a5b891211c472d4a3f85221eaa51dcef31e0a11dc77d44af895e13ea51aca35091e11e48314a35a09a11ec8224a33946637e46fd84771bfd28ce519848f08f2396a519ce5108f6392a518c04b075d28be808848f1dc928ae7f88fe9090e3b7a513c03901d9289690a847b091e3f9a0edc29703b5282e88f817e941322a40148c66821b19dc08649e98bd60a0404792f5015d0d061a08a4093c33e041408fe092e709f487a8f8889d325cc274434195e60d0454947ef93d213344f044e98fde13a2494c77f12520e0a503cf3108ee3c6a502c7830705278626489e493771a641704897a3223b8a327c7810c9d193644b864c866b26ec51c83351439277e3c1864c93970fd421d49bf8f06193444f927893770d2c19b8a84934302e4a4d498fa45645548fe497783da51a24b9c7ef042208344dd4967842208344df49658b5252524afc77d09864ff4609495d810e09724adc1f503fa029c88f4805900a43e24acd0f903be0c5a4aac6e9067e08544aa4957899251f24aac67d0992142c9b049538cfe24a4435494f894e053a494cb9b0d75203e288927e89cf131c2734805901e2012493d21b0ae5249619e833f148d2446a7d947e91ab1dfc46a490f86aa2c0a483c45707892416324864721dd20d641a8f7c91fb415c359905a91f708542a348eb91d6261247cc699294923de1aa904091eb135c99e48f385562492086c10d08c923c69518610878707ac2a940638786018a476c20b022e3812475c961055626b2474c95712f60aac4cb48dd91ba26aa471c91d12260aac48648dda1fa260a46dc3bd00c52366324919e91af416c77c82d3206d23563b98b1291a70cb416448cd8f060dfa13ac0a104e9) (ReplayFast.packedGroup 6 0x2146694846d1a4921361ce80030c8232a442684051ad1213600186411952001423684051ac91ec64268444888f36cc2368da0873b001400186410af214c4295839d0d66111442788890b850e761ce800500060fcc6948641195235a486684051b650e76002800307e634a41ce86410a6214bc295804102060f2c5c08ca9088a32546b4885117961efc44d8c690c02029401083c1077a09c44c388ef16310fce3208579168632a42418849109620bc4138c43091e46f4454848908ee008c0168dd50f620e7c04d83f31a9a30345c084471b390fce23b848911520fcc4f9840d1b4127ce04d839f091222a4247840d18222e1c223c10300ae00821f9c4771a922cb45ba4003800a15e44f980031a72120c6dd8489091e11dc6e38c1d1b520fcc2518d5b188620bc22388251af20e940168c2287e7040c297852b08c213bc2898519083a2cfc51384e10cfa2cf2001c003082e27cc5ac8b791a5a103c68d80050a6214b41f985e30ade0fac6be8cd110750fce4f98b5900062de420b840f1a3614c429590e318b643541f94b79881e105c5bc8004973b00ec0624b798af2122424784771ada30446d08447188635449ec856f079e438c5c38c6d1152458c1f944478a6214b46af400396b227cc00285790a6214b4223841b17ba2e745bc8c43106620bc41e8825074a000c01683ed17812e76002857908ee2eec25d85310a560eac2518b9d0c7e11144258827074a22a40168dd4973b00142bc84771776123c5978bc71bb62e7467c81030ade118428c8620978f00142478b2f1b96300431081030a3211825ddcbc71bb635925bccbbb1bb63512223cb5913e600142058b791a5a11cc692848d17f2040c298852f0a56111c424882f1886345c25193d908c215b41fa83cf130e2c6411380e900b60f125bcc57909122f3401683a516f2209a5acc9f3000a439c5ac840b17b12d662bc8b5909062f765da8bdd1a35439e20b8bd997b2120c23f8d2c97b334a42448db296b334a45e58ddb1ad127ce5ec89f3082a101c5ac8bcb1ad22f7622a883b16f3212c5ee4b5997ba2124417914716f211545ac4b7987aa14bc8738b7896b30f542978b5927b60f1c5dd50e7a7b60f1c6a250e38a6214b4297852b188a1e7c941843d162e134459049f397b236ec298852b078e356c4f98c4297b30014298852b21ce11fc6e38413080a2f648718d78a1cf10542088407000a14c4295847f179a35b4871c45521ab20ec4258446a19f30442438db2a19b11fc2468c0ca19717d42b94c2387ce308a82ec8311885376e016845522c60e926e5c483091e11dc6e54dd597762d641e78bca8f632f046b68d6516f235a43d88c009b9715bc2fa8d651a8a35a49ec8c0087e714c429680930bde0fca6d7c5310a5a14bc2958b3307722c82429c5e910a644c43034ca98a6214ac4298445109620ea328c5310a5e14ac58c8ce30c5e1e3c3284c958a6214ac20484451ad221248a388529893192465445038b36310c359882f0a052cbe1d3858f192a3124298852b1a7236bc6e58849165e11126e5d14710a636f62068d1a9b5f31245da85891a6614c42958d390c82111442788891096223c6458287188e15743f04c95989232542c48d32992b312464a80049afb11cc2468d2527b22fe2668c8311886345a64ac5671a5a32542c78d38992b14c4295864108e611146928849105e310c68b848d08fe2fe49ec8d289893001464a8c490b1e334401784890ace371c6088b43090621246d9882f1886354423b93d91b4133462c78575074a209c4258b430912371a5a1c5310a562d0a624cc95000a159c2ba85310a563124016848308ee0e944128827105e451c4258c4308aa1114320858f1b52356c6bc8dbb09de128c22f4c49800a11dc0028c9519a2105c6244d5f906620bc41e882507da000c1d24c49800a325466884fd1abe310c241848f1891357e2ba85310a5a14ac419882f109a20f44128445074a190400183ed184531262b385310a56312422286411b5230746dd93d91ab531262b385750a6214b4424884b228e209c1d2800307da357c624840d1aca4f646a24cd18ace14c4295858f17b219042228849105e310c247848308ee33e222ac5310a5a115264ac005192a16246684d5f881a300269fc1c5267d33e65e38b9d17764f645e54cd1971a33442448dc299a315d423b8da50ace32bc902848f182d32be298852d09de35cc4548825228e214c1f68dd10122105c5e94c95800a162401a8483091e11dc6db8c171b4a05bc9eb4c49890612246d98d9d192a35a2611cdc717b210346bc4b9781360082597c64719152cb6244848f1aa22ff43d8c16f144d001667c80050f61214e298852d0bd20faa3d8c7b1165e3752002c00504923122002c8510f6a00146118b2d172e009c02580688f6314c429589f3165a2e5c4298d3f0a6214bc3d84b2d90a634fc5968caf109220bc4298d3f18860f2c6af4c438a6214bc6214caf90a634fc5978b2d87ae3752429c0051846214c2428dbc90a70014611802f0a6214bc2958853074a155c2bd8dd5079a357c1d889f3a0ba20ca429c5310a5e14ac4128827105e212c2228b2d1baa0f341ec885288ab02441f64005800a34fc22a8d7d13e621245eec5310a56111a3d8c3c90f612d0e3208444965f14c42958445165b192465749f38a6214b48a383eb07da))) (q (ReplayFast.packedGroup 6 0x13d4223846d08023692223c3b30a06000c297852b1b6e10061e4884314de26521f5c3b3073a0eec31b83f508710ece1ce8503165e0014298852f0a562c6426c898708022e341d98bbb24362f340fa841309f10ece4c38b8d079214c42958b2f0006140c1ce852f163223fc26c8401000a14b437a84b308ae15cc2f183eb1a9a2e041d98d6887d70e7400284d908fe0fac2238b8687d714c42958b2f0006140c1ce852f163223fc4c38401000a11fc37a84b308ae15cc2f18b8d079214b45e98d6d1aa20ece02683b3106620f41f54bd3873a0014223c52b0a6214642234b8d8a6214ac0018503073a13644c38401000a36dc5c68d7308fe370c209841117a614646e88025165632a43028c1e896713ec0fa84b3079236dc2368da4979706540104401930e1364298852b11fe14bc58c839d0a06000c5978005179636dc1f1846d07820efc2008da497972cbc4c3840909b214c429588ff0a5e2c641ce85031796115c5e683fb87f615ca5e6c52f0a5614c458c921b12ee262a5e5cb2f073a261c1e485310a5623fc2978b190a0612c41fd83f28803116422b84ef0ae610040108041219a433a4c3c39d0a0600144c38a27944e120c23f846d1a5a13bc6924a279a5211dc2448d9d09de36ca4c3c5310a560014223852f0a5614c458c839d130e23fc28184d907ba0f942d28b2f08ae2f042b949878a6214ac0028b2f0a060e7426c83e507ba16942978b1911fe1bd427984fb03ea12d43508b290cfa2f3459544d9800a2cbc0018503073a1364298852b11fe14bc58c852910a20f445dd8987096612c451381f503da07fc0a383f309f6100498e485190a236da4c3c07f000a2cbc1ce85310a56000c28184d907b62eec2978b1908ae23fc5e581f5028644844f88bd9130e13e420085730b92119c5944bbb8a6214ac47f86f10dea2cac2e48bba97b314ac29880050006140c1ce84d907b62f34595867d0bc22ca25e6c51907392f2e0028b2f0006140c1ce84d907b614bc2958531163223fc25b806f07e62ca433e8b2b17830fec28c861708311366298852b0a5e2c641e583d7006e36dc23f848708da370c60b8da50a32146c0768b2b028613645ddc67d16511a960fb843309f50e7628185310a5a14bc29586a5073a2ccc5908daf14df12cc25881fd0eca10fa1cec5030a5a14bc5dd839d17822ce21cecbbb0d4a140c001800514de2f1c1dc839c978f2b4c350939e9777140c5da46a58a0614b429786a517762f1c5da8b38978f140c352852f0a5a2eec5e0c00513261e4433e8b36932714bc29693af13252eee28186a500060014298852d14de0ee45dd868316492eee28186a5176b1e2c28f854c94df14c42968a6f03da07bc111821d096e01bc3b2843f164627bc5258b598232119e266846694df2b4c30887550eae1e2c25b8c29073921462418d328d4b140c597852b0a5a14c45908daf0a5e2ccc1d091870d4a041c8908465075243cc1ee46a59caa46b43b286a508721ec61fb85728a070014296852f0a56214428187b11665289e5138d25091e3022513c47716b121360fe84b88a07140c001800514de289c426843908761d7c0fb84fa944f29bc2818bb50872140c5378bb5168614645134bb5800600141e683c7079e34cc5c68581091232bc6e14a2794de214459780050a5e14ac5138b798d062cfa513c3a1144d2dd628c8b4296b311ec5fc4b43887210ec3af933689eb13cc27a875f26912cb60cd92b294df2144002852f0a5614c458c84d50d022ca2513c45717fd226e6378b1e90a3136c26880050a5a14bc4288681166d21462688503000a0f0c63785310a5e21421e1c78b07850e76298852d07390f0e28a83c315811bd637a86f90ae5140e298852f0a56226c1fa8a271632140c26d8b1c8a07140c0018b2d1b86226c1fa8a27097629bc0024b2d91360fd42978a270a62140c2958b190976000c0028b2d163a13741e989ed130e119a596c52f0a5614c426d8b1894df14bc2958531163219f42468b1f276a119c4f64a27944e226c1fa85310a56134426a8b28930f123c2468d2c9137140c44d84d1130d119e3a781dd03ce1d2423349878a5a14ac4c38b45144f1a0400249f381aa10fa4c3c50309aa226e297852d0a562ccc4588b090976000c002889b166e14b4295852f16661d3c0f387490cfa2ce49da929313ee294c08c8a6f0d79226e296852b0a5e136c5994503800a14b4297852b0a06226c599851f167219f426d8b36913714c4297852b0a260fd458c4851963a19f458f484d878e0f3469984771b4921263a781dd03ce1d248ab45038a060014296852b09a21ec626a86811689140e00285310a56144c28c83f5088f1a0c59540cd802203321f9c5a30d4a15ca1cecb230cfa2c92001c39d0a06001400183f3088e2ed46de86411951111e1ce800500060fcc32085790a6214ac222884b109e223c44484470aba182c1438c8a888f1f84645439d888e0f1c1ce4503888e0e741e3800500060fcc696800500061c1432085790a6214ac222884b109e223c444914b0c0d111e002800307e61904298852b27161ec468b439d800a000c1f986410a6214ac1ce8ca90a06111c42487b198861ec441948499a2e10146a245038c8214c42958445109220bc621847f1a99111e2bc8db30a0635421cec00500060fcc1ce8851109a111c239847f1b39) (q (ReplayFast.packedGroup 6 0xffc204803d01762afc890868909aa249a1cdc39b084614ac2988005000614b45908383032210049df898a88030ffca0a439ba886000a1c1c593000500162598005073612cc257838308ae00143ab8753000619ec3a681e303ba1d24297852b09ea4d341fa889d0e4e1f7c2008a550d122cfc0f781fd28321e4c367817b16160e844fc44f589660e0c00280030b22162c2c283e50eae1d4c1fa889d0fbe107406a80d926f512ce1c1800500061b349a687270d190fae1f584e2895f31bc1c14437844a0e221c1c0050eae14b4297852b07062ccc1dc843f01aa26721c1c4b30a5e00143ca852d095e2cd43cc8b090706000c27a858b0b0a10da27ac0050f1612cc35884570d12000a1c1c0030cf61d3c0ee87490c82191c1c144b3800a12cc296852f0a562ccc3c88b36896712bc0028757000614b42958b450d9a31ea257c00509a20e6a22ec2270a9d115e00287570eaa000c33d866d0cd6115c22e87910f161e6425784bb07d61d3c29681dd0e9214bc59c8b09166e13d463144af800a11743cc878b0f2a1e4422b80030cda19ec3a6852d03ba1d2429784af16722c2459b84b31d4213f426c84f58a5a14bc198834f0672294c8848afa89b31c4496688ca896714bc2968b35166e2c2459c80030cf61d3c3a489f7096616d435b88ad104221aa259c4cd000619ec3a781dd0e9236dc35c8649174912be00280030cd61d5c3aa83ea88bb115c001866b000a1d5c3aa852d0a5e14ac59983eb87720faa22bc0030cd600143ab875307ea100221ad2cd0701100621c86a50fbd0fae426843e86130fd41dc8b42800b00141f584352526100421a83eb0a3e001418483eb086a115c2a98223116214b40f387490a5e31bc58485b913ed115e296852f09761334308854d044614544fb44379892374221ac003215a0c22200c52d0a5e31bc52943ff8cd219ac6da43eb86121ac4001868d0a5a14ac29780051666000c28c852d0a5614bc59986f107ea52e433584f486130014001867b0e9a14b429481e303ba1d24297852b07d62ccc4818ce306122954090840106623afc59f86f11e7a1a143438735086e52e4a0c83ff16a610d221bc6f11e7a1a143438735026252e40fc83ff086b414c3b7440187d614bc002852b06122954090840113f2338c2968b33000614a421b8b5517e6506422b8435043e265222bc52d0a5614bc5998ae5222e32dc15c8afd088f066c37e832a886b1a8c91981410cda20fc0cd8b2d230210d4103443786aa0d1c59f8b0b0d0a1a1c566822107190c261f580050a5e14ac001852d1666338c20089f9042e10dc59f8191088e1174257869108ae0d245858309186d12be297852b0cda19a4919832b15ca2bf419f82b9196d117600283eb0a5614bc20089f9000614b45998ce3042e10dc223833108ae1a44334852b0a5e0fac002852d113a2cca22bc0030a5e14ac2c8858b0b0a11743288b3b08ae36a423c8d38888f085c296852b0a5e2ccc0c88ce3000614a4335846323ee1a4491981070aca162c2c286511676111c37e832f0c4e037ca88443783221a1c88e851d283250e2200c00507d6338c296852b0a5e2ccc001840114aa047c2578b3f223a50645a98436895f14bc1f5852b000a000c671840114aa14b459984af067e2bf437e889c895f1c0429783eb0a5600140018ce3023e100452a852d16661174348866911391176001852f0a5616442c585850ca22cec22b8d39183a343ca0c81c71b5211c46e344578c8e190465144478a5e14ac57e8ae5058a0ae46648641199910de297852b120614b459985290de23cf421b4401823206740a8852f0a56240c2968b330e9a14a40f181dd0e92100459f86f11e7a04ac5a9843797de1b143b743eb800a0fac6378992880319ec1fdc35507650fae296852f09b631bc59b43a1869e0eca002c00503de07f41d083fb07d614b42958b450d4213548d643fb800600141d083fb077207bc20084d714de4f5404393c088031d3c29681dd03ce1d2429587f513fd0fee00281ef07d71344308438387062e6c35b43a187420fd498d43a1800a07f43b28437096e13543b2800503fa10dc25c8459000619ac1d084351686037406c81f7283e4a2434480210b22161420e803107bd001600283b913950ece2889341101d0016002874f0a5a07740f387490a56134426b84d513fe1fd45a240058006001499083b30cd60ee453743b38eca0ee4a5e439f873e1ec21cec39f0b16432a002d11b0ebe00140fa83f5095e10ea002c7652359000e281839d0006532c0028003073a140c59787550ea61f6c1d9854f03d607b427c84f72436115c1fd43b3873a144c001439b8eae1d54633400580060e74298852f000a0e6c3c88c6f16390e6e281800329960e72002c003073a140c00285310a5e0e6c33e83b30a9a184428a81ef22362c7a1d9c0050cfa000c1ce85310a5e1e2c44d439b80060e7428187572995000e2818003000a14bc29583b3073621441f583b90bc21a0459e43eb87660014281839d0736289c297852b087210ec3b281fd235a2dd45bc439b880200145978503073a0ecc1fa83eb0006111c25983c9087210ec06c80dd07660e6c1ce8b2f17fe11741d48020896736dc2438c16888f0fd41cd80410206111c5a183bd00421bd49a944478206010428d812e88030014281839d07660fd4001852f0a56) (ReplayFast.packedGroup 6 0xcac37b86908b9308640e745b98b1608d2297c797071514b62b1856d0d21078e19f81e2817b09b404e80bc8a573c0c23c904a8a5328d451d451d8b96175c2b9450388362bd421144f58afe15ec2c090ee89bf332c05844b78d460bca259c4dd095f021c0be4467a44a194a229cd1504710fb61bb837905722982059c02b034202ca165c45306ea0b2c7598c2708390b2e2298d3719120dd41bb837918b20fb413d8a6314c20b2c9b4846685970ddc1bc8a6106ea298c5fb82cb08cf0ae465d42cb86ea0ddc1658b8b1a4611ec69e445399120dd41bc837308a62f8462c83ed04ee43a2229ccfd07ff0dd40f881f906e6502c1b1836127e62c4a1f6c009052231621d9c3b31e7242ec23c90d88767197c242846f21690e6e1cd8b8907fe019c6c5876b040a1d640f98c9f0cb219241258255010a0a8c8ca83b287d3114c20c43b38f9a25221cdc3ff04ce009c1d980650736019c2b08d8b0ed608143ac81f30a6a14e464f865901de19244c688df11c201a44cf87ad0f6a1e74416888b07d2481c3f083ed1add0ffe12b8cec87fb162497243fba65e22a21f6cd2f080e37221d9c5370a72012c0268c3c8743109c4a0439b81ee03d466294491b450e0e3bc88af1036541c40c41e78eee4c620f1c2b90dd219fc0f187c283af0ae40eb41e3900620344ac41dd8a0e4ce20d6c1ed2329015e3a38745089e127c276886710b500de1bc86390edd00c69128658800b083c0d640038a62000c002852d006200dc29790a0800700c425d8037000a000c33d874f0a6207740f387490a5e144c45884d109b613745828b1d13da0fb4a7c86b914920444456821d1b9a06440e7882116360cc44664031806e000c01880570a26056e1d985910a9e15340f58791185a0e0a02bc0030062164401b80050e9a14c429681e303ba1d242978b1700ae46d4583867b0a3e14845928a4b02b60e843088ad313de1d54344866b23b900c601b91b5000a000c33d874d0a6214b40f181dd0e9200c4583805709fa0e6c592815b15a62c8c2908a4b069e13621cdc51f006d056e11189ef043a0e8452540578a62001429680370a9e089c4c44031806e000c1cd85690b16161402b815b03d607b411183fd0a9a0e0c3aa875309f20fec22c84b708460f941e0803087fb144c01b415b82b600da02bc03700ae056e289854e80af000c1cd8585000a14c401b83ff07ca01942978a490cf61d3c0ee81e70e9207ac11189b500ae2f1c52884cd02b5015e297803707fe00142988a4908b2144c001839b0b0a00dc1ed83e500ae162c2b4854d0ea613e4018842287f700dc1d991b5000a000c33d874d0a62078c0ee87490a5e2c1458f83a113d90e6e01b83ff076646d400280030e9a14c40f181dd0e9214bc1cd83fb160a0ff452443ff8a2e36aa1fecb1f0cf60e844f684df0d190fee00186670cd619a401b84b503ea2f6a1cdc03707360ece3c585150a990e6e00180370d121e44a65438389ee1d4c2a640c78a2a04c201bc005000614c4297852b16320e6c01b80c7079a0ecc4f88143070612d433386a126250e0e297852b0a62001458c8003070600dc1df80c7079223fc2968b210cd615cc1fd8bc10d110fee2f080c6876714c42958a4d02a204641ff86d302562fba063c52f0a5614c40028b19018e1354350839b149a000c33d874d03c607743a483b30cd62c3c8ee8b2b07f627c21d9c5310a5600142978b19018e1a8401b83bf073629341c188ff000619ec3a6852903c607743a4857307fa27c408c812b16a6305c1d98b2b237222d42f88b270c8230721d9c3b306ae2a721fec5310a5600142978b19018e1354350852d16420e6c8ee845907fa10041f28457808204ba200c033025d0ff6063803707fa0f2c2958531000a14bc58c8037077e0e0c47f85730a5a2c840018bc10d210ff6297852b0a62001458c814309aa05e410f898a818f14bc2958531000a2c641cd8a4d0706000c3a781dd03ce1d2459480c703ea0ff434743ff8a6214ac594867b0e9e07740f3874907d90ff633d866b0cce12d426b83ed13e1031e298852b000a0e0c2968b2111fe14bc58c8037077e1bd400180c709ee0a4e28c868c818f14c42958005070614b459088ff0a5e2c6401b83bf0dea000c33585730526000c1c1866b0d1214ac29880050a5a1464590406f83322f2a018c031172d00de29580050a620e6c526852f1632000c33d874f03ba079c3a480370cd6199c06384b113e213541fe40378a560014298839b070614bc58c800307fe100401b814300de1a3a01bc5310a56293433d874f03ba079c3a489f1006e0ff659483ed82321334a7c40378a5614c42978b1913e229342968b210d4201bc0a3811924862ff45f786d307c6305c01b8c430d2620cc04483fd107a0fb460044018a5e14ac29884af16310ffe29580050a620e0c2978b19000612bc1ee808707060014298852d0a562c8447f839b149a0f6c1ff86f507ba01942978b190b6a000c4f884010d422ca42668848880314c429589f10b6a29342978b190a5212dc0f681fd03fe04642338b290da6456c44f8bee87ff14c4295852f163216d491885c913e22d64594439b800a14c4296852b1642146c00180050a6214b42958b210a5e2c641c1839b11fe115c1ff82a50ae61aa41d483bf09661a4c58083fd0802107a259c3ff095f13543474457854a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32f26a6c3750a661e2c37985a8979b14849d848bb9176205445c885d1799352634d94e89a8f185430d85729a8b185c30f8d14965313342658b28837f06fc32d47c3a6fe040488b87c3025916de08085b69a7b16143698be29a7318bc9574d378de23e9a44fc89f061934ce3c8920e826304c42014d2f8b0a1a42696c5830c41289651289d109822a8a694c05f1aa534963c0927c8337066c37e93b908c60caa691c0a50c0209c22d3c2370b56169c56a4d2181ba008268fc7350cd651848fe4bb9a8520ed25d9d3b9081a2cb2583c7650eae1b722e1c0b901d117062e185570b812bce0138bb28b5316a457949c3a25234643ce828f17711fb64e187ec802b00545834b1d802a2c72566c0151599346e00a935a8a3b005428e46f5802a1bd21f9c01507e5119e00a846680df00540374031802a00c22e9c0150ba5345e00a92fc8b8f00542e345d5802a17525a7c015169d171600a85c49a2b0054690418d802a0632687c0151e79282e00a8a0a934300544d0495b802a256a3d4c0150f512ffe00a8bfe9a0700546d345a1802a168267ec015276d33e600a92ca99db00548c44ce3802a479a668c0152639333600a9224999700548784cc9802a46e2662c0152339051600a8144997f005488f4cbb802a4482010c015004115ce00a857295c3088c5704cb7869e46949668714995f132ca114ca9a9b226aa38bc78f0e2d31ee2bf88c889ef13dc2814c118ebe19625bac1f916e91f8e10787e297fb11fc5fe4747a7e61d1a463c0db118d139e26a8c7a856b1dfc2734261856a098247dc19318211e163c288fa980b1bc4a90484985f62122001c0031809325e0018c969947000c68f4b7d80062df264fc0031b1d32560018d889917000c65f4c65800631925e2c003178932260018d9498fb000c6b14c6f80063602636c0031b3131a60018d4698cf000c6c24c63802a48d2630c7732a2509862fd8260857f1a9c15f4a678ef231821aac355224524962438a6686670ccc49248db81ba236a072d25f01c9316e06a87de98b3154c0f682f69893141c5c04c3d8006340a61bc83d14d530a611091f898471d5c9804c1f853a1d5c0f79194982f33a41b047178bb646c2177c6f10e7906b617882ef0eaa06b238ac7170e8a1c52387c4cf0e1d304615d832e981b0cac19385ff0f3d2e360c78b8d065a19d43a982c705f230da604c6c30d9a1dba600c27b1bad2d4e2ae8b4893bf1d943ab86da918b3b3446289df16a52ff6241846d21612fe623f847d08d242da5a3c5070a2214345a34bf7841e08344bf4bf38f1e4fc25cbc785172d1f8e28687e297df1e3c2ee86dc97bb1d7c39e4bdb8d461e4426d913c97b31ddc2a14bd38d3251fa5e6c44f093e077c92d4bcb8efa14fa5e3d07f08ee424a5e0c75d0e792eee107850d243e21bc3e587e2974b1e349564b9b8af216f25cbcc0711f52e4e3c69464971b0d645ac4b8b81a61fd25c4c7910aa12986530848308d6418a3edc30b0fb52e1e84b846b21092e06106818703552de637387790e212dd60fd876e96b3063c1934b558f260e2a5a9cf3b08f2436a5a2c6dd167f1d7439d49df8976277a59ec50f041e1ddc25e92652606150a59dc52508412cbe1ac8b2e94d30b245344b0984364e82534c22105f6050458482f28c9f189432745698f1a0d6c53491fc802b15a400a82349673425484d847121012cde26d8bb4966b07d40f681ce9667435c85c847721c91d0e06f8742965f442491e4b2ba7e6074a593c2fd0d460bcc0f691968ce719cc22f430386064c3a592c2170c4d2c8e6ab81cc963f1cac38f876e963b162c5834b1b844a465a224cdad0891279e109821513cd2c6685290d1091e3c9258bc5f10be61dba589c3152a4906be1aa81ae936b26d41c74b058d06132c5824b0f8a4e140a49bc34b126d2c263aa9194960f479c2b985f705412c1628581e6937b047c09089bc960314640984afd803604b20a3c14713f12bee37187870d211196335846495cb1d943ab86e2959b1a143438572959707bc1504ac9959219245654ac9a152191c8614abf8a420da254ec9ab235e252a537c35515f1217e882885e94c34114236904c94ab3c8423f8f1a94a7294c79c84831e89294e242848f21d5294612a8f04949316b435083c484cb09ec14885eb1a32002c13245b7838616da2acc2790ab128ee0658234946b4b9c3704a27850a44d24ffc6490c863dd24fcc6a1096927de151915113df032c55049038bee240a4f6c1fd054526d60f782a2933f00bc1d249939eba0a447ca498d8b0215ec83a49898af6503a4c3c02d12e715ec2ce917c92b319ac1ce44df8af6137a059c2830165249e3aa87650cb1240e09c826f013a0a8a2acc02d011e02bc3db87bf228620b41328559074923fe3cb924c91c318bc45948df81a60a8a466c78b275d23062fb8c44916b18743c4923e915f0cc473f88c112e5227e35693fe91372e4c903410d89de0432428c3b913e5213680d8e9905023e2a424c22115d1210e37d832e901f009456447f5847a0a8a3edc4e1095d1f0e3518c7c8f630c149de474f86aa19fc38b460f84fe183c89791d68e9b15942b786908e9318f44928a368e8f0dd40f881f906e60d8458983628dd31cd46bd46b78a6e4bb2344c12b0c950c4e0c28312829b0534356823d05ed197e8a2812d025e058c92346519536) (ReplayFast.packedGroup 6 0x15ca08ec55d07dd03d6368868c81d31e7c055c5651cb9009e3308450801b4e2c08e8d53001a03d429b8535004e334c5de9218804f047452680f508f6123c6a8400d801a03a41cd8735004e019e3368d7a804f19ec07a800d06620b5c3fe88b9004e03a41cd87350476047462f8205040214cc0f9853519860954a21817916ca039c0aa89211232246c37387770e2100ae2c58394804f0034074839b0e6a08ec08e80f504ce34f45f4400d81ea0dc400694112892334a006c0f5001a3304013938b1979009e08e8d5301ea11e45f4400d8ec207ec006832d06e24e2c08e8d532432047433685930b2100360068371023a354c0f981fb0ab6072c118806704ce009c0158bc9271611e45db402b840a04740f982550ab6039c133802b16fe11e49c58b7080572b54033856104ce516c44980ab0056324a055c26703420a0c491402b81220e5c015822d0cda326c07b87a10fb24ddc16f817e804f156c12f811d18062f7c01382551731009e0d0802b012236c407b8399023a224c1248c4b196208b414180aa801b0dc408e8d531a0a2fd4689839901ee19b46fd85bf0ab62ec4a2d8d01012204746a98bf506e2344c12a8b6d004e03d416b87f9100619b43b582050eb214dc0f9806715aa1584449822d08a6003414787dd26ee0b7c9ab82c700361f943298c87071e039c47445bf86e2344c2c9866d023a1d840fd832d0b230b14180937e8ab700ec08e876b040a08d42b2824905461e7a1b8c5350a6e04746a9855b177a08c41b882668ab703d465c82d317d10dc6169847b1a0908c612b811d823a33ec1188cdb05a62fc41fe8266846308c407a8cb50ed608142c48371063608d41268011054609b21b8c2310b1239746298baf04b21dac10281f3049a30bc1518c8301ce0a4413c8938846314d429b80f5196a2ef4672811d175633ea08ec0f5196a19b43b38201023a2b5411b82f502ff0b1c0098e82823b14d429b80f5196a2ef4672811d17e207ec102820103e6164208ec0f50f8632d207ac205040214cc29b81f303f603d41668a4d04ce096408e8ce702fe17844fe411d81ea0b34167811d149a099c12c8b69049a30bc02580e907361b441e9920327c6337c0a88c7b19e90476612889510f503d615b82310ec207ec1b880f505a2047466d832b1a26504412a8d0516da1994013825700ce2b542ad846f1a0d156e12a8b6d00961584074839b282234141cc86d524062ea49f181510ade344403587ad08a2270c62b411d86e20b440888205040207cc0fd811d19f65044672855b00ce164632e85908ab70b4467d941119ca081410081f303f6156c2c8c46f19cd156e480941119ca4c941ea847919bd047612a837104ae03a41cd8af518be07cc102944301ce08041b8811102f22b54a08806701ea08c49c58591023a2f945c1411d81d20e6c02585bf0ab615ec2bb8bb71a5634ec579840b0f5a047468e45bf80961584299853716a234ac0aa8af31236245c3da84c3111616fa5a8c48508f2367a590c11f11c52bd612b806705a22e641248c4b279e4e2c6a0437186e22fc4526c25704cd292e0079350912b095c67d47c38b1200fc12687c28f5f1c0444a44d389a60b1a2d2c033010e2d9a2c8c591005e00a45ae459197f6009c5b845398b4a0f1222bc0c129390fa624a87ae872b17dc3998620823b02443ce40f38b9a15ca074c11d072a292c074847508d203cc1f483d307920f5c10081f30a6a14e46078d4f08ae04ac00d817f0da6361c98984270ade100c6b543e981d211d413340f381d211c4234847501e634ac133811d09fa1614368868f0ade0fa421140e9823a50440748b211a4d03a608e9411072a03a4605812b0b2205b46724591823a50441ca8a4b01d2302c2c88041025e293400c801b0256080429b81f30a7205fc57a8d4b078a15b4185868e95eb50446c185350a720eac21383e31ace1b4c201856f262503a608e8395149650445a883d51b0603a45e484091ace109c1e38d4a81d3081429981f30a6a02a40d180e9126224be27f892e81e70e54525811d28222bd45d18d27082a101c5e48d671b06109c6a583c901e60f1c5a84ba3823a504457a8b2189164b9c6054af5823a11d49738bb8949b0f4c133411d949a13f43b087590a6e14d429c8739023a2bd4203801b08c22c846d884711a812c862398d56949b0e542998535168e293427f850514b9293629a8533168e29642858a56823b0e545d18b21023a292e526850714952c866bf84731ab5292e29985350a72292c2868b20823b109c08e847308d211c46b08dbf078e35026adcd67284e356a08ec11d08fe12246ad94271b3e352c1e38d26823b36c408e8d60949b14cc29a8539149a13fc5254ba39746360ca138d9b1ab712346ad4ba388e6366a53ac56504690e5627e81fb03e60dc40e6944314ea0e545d14d5f8ace08d253ac3710a6e14d45dc8c0b14ea30946adcd5f1ae92ee6133846908e2356c607465d840207cc368920307b205da1cac4fd03f607cc1b881cd0a6e14d46af848d08ea122c6d88d412892117c08e8409082a0f54669865d1ac20f4c6bf8d9b1bba2e641188395009a019c2f484270aee15845dc4d5f84ce30942448d5b87a62fea6abc4891a4d354e12b887a955b142c27f8aac9347142c4d14371a5ca162443d42ab85560dc2449c04b009a224a6a8cd272892)) (q (ReplayFast.packedGroup 6 0xa1c6f347bd8f7a08e40128eac85070a141418def1cf608e475d452b8076460a04bd38b0b1e4fcca0582350022008c04b87e50a552ec67588bfb1d59234e13b82831cea3a1c6f08bfb1d0914aea4e863f009218744698bdf17620a445f240978b1e4e2c024809719960a7c2b6852b00e1025e2c78235051e008c9f9938b0092025c5d8cbb116ca1ef6025823900d21ef48404b659c8a38ec5b28e3c97eb08e48409085180e41e25d8cc3d1862380c73c8f651ed2011c7b0409797620a0c2c78235002204e4011940b27e64e2c0248bb70de60de414783df07ca025c36a87310e4a01c420d85a916a2483204bcbf5181237b46f48deb0b3a025a604c2391d7a3adc75c8c078af219242de4bf59cca0b4c73e4bf1810a2e645f88bf52539300e14282831bde3b0473d8ebb17f71eac154886897eb4e2c72e9443173715d42b2879f00922fd45f7885f173638248178f9c97eb09dc1428f491c1640bc7d24bf18092452446f4b9b84f60a4484f8e471736428a5f7cf4704f63daa5f4ce79050e3daa5f2ced71f423e74228c59d08a12f7e7a382791cf12f26062801b062a12ac0a74bbd8c722c725b4cc3326f524de70482791bcd067e32d829e812f19245894049849a025c1248599033e0924024809704822ef430e8097009209241258241177a0a3c791938b28161a345b48283126e39a25decbb9163a0a845db85252816074a5dcc1f703de502c0e54bb78b1e3102024c0970492166412482370012163c11a800f00260124297905707120e2c5508c410c42076456e81eb03da07bc3aa856f065a0a8416491e48093163c11a80110492025c02487e50565067e04b858f046a00443f2824905650126024828f2716092c124809716d10126024819f176318744694049851e4e2c1258249012e01245b4ce9d1c4a40f466c8cd5206a011c81b40498482502c124809705062c741598e69052a17dc024893785a63aaa469c93716d116662cc828505063aa2295c3df07ca135407242b38a5609dc1418e80812f067c12482b31cba025c74685d12939025e72e85650f3e159c2b1803b033e08dc00480c50ba2005c00d80970f9a0e2c1c487550ea607b446991e4949b1954a4e460792260ab448e42b3849200ec0cf8bab1b8a0314746828f27e6092c72e938b0aea0f9425d86070caa40dc712903d206a40fc5b38a0904220aca303d3f3049200ec0cf8bab1b8a031474682850caa4164839834516cd067e126819e8b333a74143903e8a573a7413c8f8e833f0214075938b27e600ec0cf80851499067e0cf852b049210dc12493f301a64a5c147808511de3db4274903f1cba4e2c2ba83e509763894159d3bb207a40d44548029162620b441388290aba16643fb888522d20acc2e087ed0c0d067e126819e975f1e1c39d4bab819639720cfc24b2716067a5d1d07720de1234781419f81d600ec0cf8b99149b0f7c0308249149a0b62295c24b01d5067e125938b1eda034c94b8b9904920a141f283df20b24eec8398e372096067c212923709464184095852a973302149f980ea971f15fc22488a8970707dc0f781ce96ff1d743a986dc96e3258c5c7897a96db25bc5c7899a926f0d3449b405d8132017499f4b6992560d5c4c24b678c92260258ec7650eae032c03885f115422b3436e4451805e2c4a16bc0990c023acc5d9840280930de4024419f8892481a024c58b163a2d4431040478af6009432493631412306441688270016012402387bf0fee221442580ad05661704225820d099e232c8c7881f033e07a202ec09905ae06e402e845086bf0d7c4b54b658c9226225aeccbf0cbd2d4639285aa8aaf1e343464239809600a403487ad0f6a44a441682390aae22a2592c5ab0ae52c7e2ef949c962f02143e64b138af645f2434c04b0b3a00a42bd886895eb15ec9944af386e61e3448c856895ab012c2ce8868949b1e7c04c856b149a09b2539d35d0dc2162c68a4a4d8042091c0c982bb1819281e68b820089db0404010449d8e0a1c2c7f1449b90e221b442e8865093612743a581df09d9279608f81211211278e00d8d1a9387402c3829010923314d416345fd8bfa100a307c5eb0c1d240637a84f891d3065c010454f8a9e15340f693c6917307bc95b489586ee05041004199803606648b084fa912749041944693980e51d21f9c3f30d25222e2658a728bbb0c1c2ee8bef29ba1a7c34e8d47279521ee90685f7083915463c5851f0aa11fe633e85110e291f7602e805904011f66221891a87f700a41fd47c38af2449a3d0c55b0edf06c4100476b8ed61dbc79a84891e2d1dbe23884731e411dae5038f3e8ecf1bcc1ad873c8ec3028410047598d46539a388c21b031e0d640e546e38d421354371400d801a34a22d4c00d0b5119c60068c088cdf00347024665801a2c4a330c00d162d197e0068b248cbb003458f4627801a197a0b2c00d02c902f600680bc806f003401b418d801a063218ac00d062916fe006866e8b5700346c94591801a396a2b0c00d1e61156e00691b282bf00340af4537801a44e229ac00d0ce114ce006938488a700343134451801a33b21cdc00d23d90e5e0068cd080a300340284371801a456216bc00d22a5099e0068cc8847700348ad4231801a4612103c00d22890816006876e8403003410341fb93ca12f44f141f3801a1c6439286170b56) (q (ReplayFast.packedGroup 6 0xde418689b51a2a0a646718c3f0cf207044a78200964b2b04119854b08b6001c1b0826b06360da41bc8237048208f414b8c9b190e2c92560c54b08b6001c1b08321063e0c6c1b4938b04c208d42c98c9b26b22b0412a8c9328b214642114ac1846a032c2c98c9b054607f468d801926b2159c2b1800706d24e2c130825d0256043c5608a49061a05348d583e0949330ec52483e095830de44da830d05ee053452284e308be50745604c9b84c2092472b812b1897314c1689025050e3a6a2a5c00701a624dc64d8c4b06c2152c953821f00763022625c35d1eee2fd65fa8e5c8a97152c01d929c8e531ca42d5472f9cca0a1c767454b9936034c49b938b04c208d42c980cb11be08fc003836104d2008409583e50196159c0038361063e0c6c2a592bf06420c7c134831b06f2312c3978519040a129422f4c4b8e72312c3c384e29937034c64d8937806a092c49b82349937034c0038f6706d1324e6aa8c578dc2315c54e4c878f0e1e2c05a4c83873647da05ac607153a0d7c05a896298f71cbc1024c579cae315c1438c0e98af3a8c3598ea698a739a41438f028a9717b4087422b9efa0a1c73e41c18382152c1154c4b9976043c2518459083230ce9aa94589797132433e8f71179624144c04c31930a0ab44d64c2f803604f4729810f040a16fc3574c0fa72e41a205acc03099e02d25decbbd091612348264bbda092123c8384acb89123bfa345c58f2712303a130c2610b1e001c9f9929d046a0044607868b0e5a30945de8acb23293096124830700e20a7a345c0070b1e08d40088c0f1542188414f82a10ade09240f793a10d162da46054c0f976e0d6c09c48ad904622b48f1815504f23792606ce9f04f23e42605ceab04f23e6a5f2cf9704f23a9259bc48f091a42e24f3c485090e120486048ad9f2a09e475148239cd209e476a4261a6124fcc003940b0b1e0de41308bbd04ba090411e938b046a004c41182a103ee07bc45681cd0e6e18841b181d90ade0b1c44948ad86c20da4396891919d1208e5de80072816163c5db8395145a14a2130d3f3253a001ca05858f049219149c58235001e0044009882310fa0c2c30389e70e421cdc399811f0ed645ec130829d065e07bc9f042618e661cb439083790bee04e468a8b3706ba1b6c102822b09aa053c13048238b1e001ca058379066201c454e890305460a7c135832103de07f45db872d06ba4a441028c0310821a54355830d17ca05e425d86b9115622b443a8821243e208c49546ab8d561a9c2b94c0986f209a418f8cbf040120d641a90c8980f1bd4037c06f09f11b162549236806f1e1c362803715992d9e266947e816b4e6c40188a31082300c05a8b672969300e4d282ad12fd2fd62b28c4497e31b14367820497df02fc0104b5d852a09a45ae490392060a7a526c5f70ae5279e30380070c060cc41b48d33149a26944f38b0513592fa639b836897cb1a0454e435f800e0cc4156835e97bf07f40fb8a2d0752043c6314bb9925625f4a44897a9737081419785350d5d24d64d789a706aa24d25b4c6830d0226ba5b2c31f014204e256bc31f040128b61bc872d0c2e187c2df857291b32364a5a49f78e421cb410249eb82ca0c344dac6c90db2081249bc0cb05451ef625486ae8b330d5c4f5457583e2080c07742d9813a0382153c2a714590a165b5828398aa28fc685427795ae221a04bcd150db901260b1816b0401001e04b82771d1a001c14280490b12096458f92e5050501260038277009226d2142c007012e09dc02482850b124b940e989370b310a16003809704ee01244fb8598800f09dc72e93f30aca001c3cf82d8800f012413b8e5d0b1215d49f9938b051e1ef4142903d1eb640d42ce8643000d27de5dc82a322a22ef2469d041207a1acc81c47bda0e63d7c82593bb131109de04b804904ae09549c582770f7a163ca05823503a6004449b87e511a524de5dc852513ed09de9c5825504ae012472e93f32886158c2b280cb04ee1e7c14793590546036c5b483df07ca0f1425189371d962fd45b24937850a2e6c49b8e5f1c9e21144c449378aea2ec42de8936976308e45644b9b9d9e0b4c7be4b699cba00ec12b938b04aa4fcc13b8049019615943cf88df1a364d6404c8d3f02062bce16b8418949b0ab44bf8985042618145824937a25a438423b90ee85670f7c25583e48507450472140978092025c141858904ae17841c4838b00e207ac0f681ef0eaa1d4c15182f51cba08d40088013056647ac138832b0ade0b1a141c09700920a0c49b89b584ba00d411a858f0b3124de9c5804905f20c1c12a80710f7a26d4469c8d317be24dc5d882791f422fec7ce49b58b1e08d4009801112061f9457989b50f2e2eda3dec04918062f945f48bb1050e427c5fd9082850700ec526865b27164fcc13b825505b109de024827717de1ef41418bfb1f4209ec84f4a4d812e012404293ab00e24e2c72e93f32886237c5cd427784ee0a147a48fab1c162fec7d240978092025c2c482570bbe17342f08071149a2c7c1bc852b05460a7c0fb859925ca4e2c03885f7176e240c2b991fd16a219dc2944a4d812e1ece2c487b28f7b391c13d8e0885073e7413d9082812f01245f88097006a095411a858f0b322da42e88b16812f2fc4024825d012e293404b8049051e14ac9c5804905062fa43de8be59c8e) (ReplayFast.packedGroup 6 0x4fcc11a8217001e004c01181cd081610f40038369042e1a341478151027615b42cb8241164628cc3e98eca84c309ac13089a9132a269c4ce86830d2e22ec5bc426b92c626144bd898312fa1a6445d9372841318c41bc93cb0f1e163c2fb8d15040a0c841b1414f806e3c8c01b8655006e001c1b1831b04d60a3412e823d052a08fc120823706420c7c9c583790662180c2c793f3002a08d4926929d00261dc43aa83e507be1a341d584bb0cf21134251814f040208245b68b7106fe0e0c40d896d288e2662146c249061a45444f681fd0b1e0bdc3aa923e84c3463c05ac4ff134500de130803707360a341af80b5184a2c248e282c10d1a1cba160d44316d206fe7cd827b20ed02d601b839b051a0d7c1308007037e4ccc12e8237048202d417282a10ebe032c5838ce3058219b493d42e585ca0ecc45c85330c0d0ece9c58007007e4b9c0e38c63020630348868be485cb035c0f780070076510c72e81c9038630d4303811f17460b7613d8ed4816b001c03882a103ee07bc06b80b505ba4b9c72c81cc816b001c01d8e5d038630d417280b5252630c21afc39b01a649d45d58f76837f4e2c01b839b04c2092444c829f019601c45d592e50616181c08f81bf050e0eca172c607153a0d7c4b18699026a0b9440188a316cd0e6e01a824b14760a7a146c03704c2001c1468c2504ba09041cd93a103d607bc15080cb160e338c16091db06cd0e6e1cd800700e20a840fb81ef01ae46545ce87530f1a0d9c197852b117200fc5cf452ba84a19121cdd2750eae5192146d38b006e09841bc800706c20da4379828d2666097412082c124ea0a840fb80d7065e45ec5ce817f05ba1e1c48c81010a5105fe8ed817e85bb3dec54e42c180e218d414bcacd160d0a36003836906c21bcc9c5803724be09841248899053e0a74295875700e218e431a80d7159a1ce428c85f9083908ae37d8572808f0b0419786fd08bd00de0038037008e0d64115803504960a32115c037008e2c240038359238a0a5c5fa826122ca08ac39742978b262dec6c88234845700dc003804706b22fd48b2938b161247141308249051a00441398b7b16d2036e11580db050e0e6c87740db9d7a3b0c5fd8df0808f00dc130800705ba011c12e8035126e08d414681ef01a6164c1ad93a108b61cba023c297049600dc16e938b04c20de4003919b08b6011c9738593046a004472980db0ce20f9206dc6450aae4ab2023c0370496466c22d938b04c20a3c00383310e520a1c2ad87db1872279406d8dfd1e3e306c60e80471e551f6e22d82dd006e098432292ad0f1a1cbe5b48e568e5300dc125919b08b64e2c13087290d6230e44f2812b1ce639bc7388ddf1cda15f4321943a8e53156c01b824b2336116c16e82610c8a4ab43c68b691d5519164f28c528ab700dc14a8379007e152e09582210ab50b7601b830700e2092446f830504aa098416e828708b64e2c09589e5076512961bc85a923550ece39780db1bfa2fec78f439b9efa431c5fd8e6285bb098401b825504920c1c182807111be04ac22d938b13ca06fe3fd872e81b739bc1438f40806f0984003938b037e00dc1ae8eb317ea2cea01bc0db006e001c1b1895d04d2001c18d80db037e00dc130823f052a2d7467c865f0076365c3ed8e590735036e01b81bf042e152c13080070662095412482ff0616191416e8071153a30c4151867f03fa036c0c6817909760ecc0e684fd1cb22b8c6308bcb18050ece10b818d06c60c84134831b06f200ec72e80210ac62b8c087879b040a129461741bf806e152c130800706c2116c18d81bf0766097401a82350b26315c0b7839a876709842a581bf000e0d84135831b08b60da41bc8241052e0ecc01f82330ae61ca41cd43b3852a09842a58037037e001c1b0831b08b608d4604859318ae05ac1cd41bf800e116c1b4938b04924d64211851928b2107201bd38b04c2001c01b81bf06ba3acc1d98e5d16750ece003835d1d6615946228b3a85bb001c1ae8eb327160a3401d8b3a851b08d42b280cb13c609ca0dfc54b0c0e4e2c1308379000e0d8c18d826b064206fc146803f006a00ec119825d13da0c3416e86d517e2338c335811f07661cbc14387fb9bbe39b45fd8e6e85bb30c45608606851b06fc9ac800706c60c8418f831b0a9630c401b938b04c208d42c980cb1a360a8c0f781fd051a408416e8a49039a324c08787e789de516216ec2350b264e2c00381c928a20b7216dd45905b50b765de86831e090a3611a80cb054607f41478d1b0032164c2b193590c0e4e2c12f8007066209544a7830d153a053417b87730cfe0f1434a87e70d7222ac45288610ff60b74088810f089a0a349d3828710691f9e25d83e0851b19fc3b986b914ce22ac45288610fce4e9c14686051619253e12a82350196346c2c993590c0e4e2c1bc89b5129e2924560c11f0d061cbc6ff8f2117f63d0a524c007038e040c2108db528b1253e11a85930c0e001c0e49451179a300c08f86830a163cfa0dfc00706c6152c01b860704c2092411f8295037e00fc01d8533823e314a0dfc269000e0c6c9c58379046a00842c98533037e0e6e6258e56837f001c29981bf073614a201bc54b27160984003836106d20c6c135831f06422b040078013006a08cc592825d26b227b41868037129e29224f6c87d0d5601c44f682f6929f)))) (q (q (ReplayFast.packedGroup 6 0x177610d8d34895b12b410245b78b0609b22d2c77b0d7915d63be8773169908ae19786f70455152e4f38f3e8a571d943ab86de87d74a7418fd30b003d08c61ba820504620c7a1b6c5df003d0b5656b80bc85373be482d848f208509b63308620834b1bf478e40378cc21bfa00fc52b0caa007c043829b0a56069401b8b1716120c1c13c83eb0536007c01b8b17060e2c2404381a500fe14ac13c826c853701c4295829b05aa0b763c4865285ab0a6c00f807f010e14ac0d28037000e2c5c8e2835b04f20b5417c826d18a6169412581ac84db001ca28826d05ba3c0a14dc52b0caa007c03f852b034a00dc58b80db19520a6c33f836d0f4a395a1b6c00704da510c0df426d8cb602641ac826c85ab00dc003833105aa32a413c8199054e0ae41b694ba8a574c2400f429b84aa007a0d2c085003d032e30f86170d55007e06586550196007c01b861b0f2e00c432c856d00e20c1c2ee81a50cda2c9a00fc0cb0c3a007a130c5bf23ed007e0038363006e163c11a80110fca003c9c580cb003e097415983df112616c48858d46803f0924003836306d200dc2c7823500221f94009800f28161d1c9c593f30c06032c30a92d105660f7c1f2889304c201c432c8755003e4a342958573077e138a00fc2c722f615b400f426195a218bc1cd401f81960f9425d8037003e001c1b492d107be0acc1b1818f066201c414d830d13d6235426b854b02761a9427e82608a9705cc0b881cc87f30fe43ef42e384261c3a00fc0eb0182032c32a80eb0196187406582e3006e20740038367044a53ac05c80bf259e03bc00f80d100410b8e0038c7301950ace3a98c108553078c153c97505522542143c26d04de004453a4199a9aa25aa06dc9ad05522582065c037054e032c143819901b608a49c582f916124714171422985f20e445848007238a0d642c7940b176e188411a88490ade004c16a82c9115a459c27140db854e06648e280da833300dc14380cb054e0dcc0cc878d255a09e411482f904ba091415983eb8256314a16ac91d05522432159c0070c3e185c3908b1d0aad08a601b938b045209749fa83de84530a9c0038199019608a49c5878d255a0dcc1c28307252201c416a427984f20aca16ac3df07ca108c1d986fa84530a9c0cc878d000e1ccc30f861704520c1c04b42298332001c39086170c3e0a9c3c683eb070a08a416a825c87d70a9c0cc878d000e1c841b98071255a4a449c5820507be0f941d9c4a909c50b5601b8071054e4ab41b993f50b4e15cc35b82d48567247408b89328333001c1b382a701b60acc5938199057a35ea159c28701b60acc15382f927160b8e14380371952032c00384231cb24eec1d989ac85670a9c17c80cb13de163ca058bb70c42076442482b30f261582159c03719522dec4118279135a19fc60540dba716036a13cc2a91015069612e858f0349036e1ef8037050e032c1538373000e4fd412e938b070e0c1c1f28ca9056610742118d2318be09e406d91e9055221145d889fe8567163c56e86210ade1ef43304287819603aa13cc27905c63b0213cc279050e3eaa065c2a7056600dc2ba82f9000e032c1ac94430332070c8fd821b232a1d5412e8243048a0dcc01d80bb028a47948b8936f0cca2124038839104f70fac1f240cb854e0acca2180cb03331e4c3ac40cb854e0acc2ba8007173a397406593f3013647ec20c80950076196ca2182f907220dcc0cc878d0df64ab42a589e50d5a3b5477984e304f6294a0ccc575054e0acc5ce80950136397406587df23f60be412e8243072209141ef83e5078a459c25181990a4d15d605f80c1054e089415980070bda03bc17c94650eaa1e341798367057633f216ac4e307c50ace8fd800705aa00dc153803b26de0dcc1ef83e527ea09741838385070e0c149f9800d1792072490784190aea0acc2714575801a0804219866485ab0a9c00382d51cba032c2b2856327e6510c7bc878d06e602e469b83df07ca100c8c984a90df6106216ac2a7006e03041ef93f5007608940778cfd07ca0f7c2f6811506e6001c9d5825d00e20e1c18283671cba158c8c984a9094604ac102831d021d0ab62d5868f0ac61aba153c0370f9a4a7401b82a704ba1ca401d85f90f9a001c22b80b923f60d841ef86f327ea018447d8020854f00dc2ba82ff13b20ddc0038e5d019647ec9f98729015217e43e6833108ae4afc08a836109d20f943798ce909760adc17485b7040a1dc416a8117055a0a9c52142ad855a0aa451442d59e520b543ff87fd0f9e1f1c40d88ed06fe290a2bac0071cba032c2b191fb0e5200dc3e68457022a0d842ba83e50de626d44f5830d01a2035409d4729806e001c22b83688df71c8c63d4639a972117a2fcc0370f9a4a7401b80e88ab7184c3c486190e42155e35582048a570d8c15e8892876719fc72b439b87be0f9426a88b2829f1e1c2b04037806e18c496780370caa00dc0a780070c3a0d8a1c1c48b0ed50d7e3b5848f15ed05fe0f781f72895053e01b8655006e053c8bf823d048249840fb858f28160924190832f22f605fc9c58528864317cc18fc6f70ae50b9635b86a90ae5053e0a78037006a174411a42c18ade09ca146cb2d08164ee2135c3bf0b6507ee0fd84cb09822c2a104c2131609053e01b88ff006e22d401b8655000e00dc104814f0b1e502c5b2938b06d2) (q (ReplayFast.packedGroup 6 0x2b2c7824323864608125a7d16b07492d3623b8e3e96931bcc1b04b3b874a2d4c5894b378afe2d248de4a6194c232aa592c5bf08bd2c7658e8995097e269a591d09920fa11dc8484b1d899212f44cc4b179c5a055477c4105820a0b1a30cc0070c312c361108a0a9617101c1ee4b05a67e006c87b4aff83de496202fc05f07b92bde4e893a313a52b5e29b857295831aac17a4abf8b1e09b2554c2050b521aba553c0071fde3f441448e8e95473fc476f8a9f85a23ec2017c029005e37d254cd041090640d2547c59d1135099e36586c104ce16ac6974a75800e0d149084a6f800e3f1a52cc1090659295608282c8828f0b1c8bd814694a74ee48bd844692bf2ffc21c4143968e142c0a146ff92be2a3a367c6cf0b561bfa2a5c54b113126b69aa8502926f15bc49b4991935a26a422189908bab1754102464f8886193a37fc6ff17e12926241846d20f500de01b81ca916718ec45944eb830e13aa1cfc3bb073d291e21e923687070e0c7e54a3b8c823baa4f0cffd13c24032422c2cd1f591dae77082d3200504160828844870719047e6435f86be1dac246838294531e443c5868c9427162c33087190c412826103812c93ff3b7c2388ee28def44543368109020a1bdc16249ef9db63f3c1688fac93b3162c4ec46dd8f0e1b724f6c73320ad27ae33f8fce93cf118444b49e389de11824f0c641201d2456065865d803a19723ecc91d0fb224524edc5ff0bf62fc24ecc74d0c41268e3988ae693431e1c39e455786ee155a299c56b0aca14ca4bbcfcd1f8619047e5496d93a6130455246db8eba1d4c36d47e7883a1f9c211496b88e2436a4b1cfcf1db6123c7de49619f7a3b6c4a8c4791f89253e57f894f1fd21224805494f890611fc7f549378ace188248ccfc71f961acc7e7439d873a106a18fc31f1f5d243680c8ee905a23ed202ed3df00b907ce30f81f291f71444a8e48bb8a0a22ea476c213195d063610b818c915b08444564839841620e246ac0071f0d1f6e1a28a12854f0a9c3ed48c7890e2cda2e1c0cf0b85137e01684de8bab17545a748b5800e311a158c007056115d63bd8574915f083c8d347678f1a1d9a09fc13f118d01de03f80770041169e11b85a68ca3063c32848ad897e2f0a41cc13710711fce00387f28ee70d645c644df800e137a3a7c7730e9d22962638d76803b001c00e454b88fa152a44cc89913ce295244cd0b9217a123478c454b8906152a43dd08f20f2123c78548238cda208a426c14505e50e0e23a8383216d13663b984d8908b042410040f981f24bcc8ba4333866629ba1afcaf706be48bc3b54835a612097213cc789046e002413c42e585ca08123edc7db153e2a62411c66b021d1fee3fd89c8806f064401b46b986d23eea170c699100e229c17082cf0d71202e2d593128fff1d7c39f47fda4e6055a3fdc9d7069e26c201bc1f916ea063c01b47db86920d1c51147d396ee45ca3e6c48f08f641ea3dec7bd156212fc55147bd899212f45534771982e0da23acc21303cd06969dc84630349169e00485a68e8f1414554472f9f023f5c7a68fd3009e3f52394cf531ffe3e147fb804f1fe51c3e3bb92568d530f7c1f2813b01a24a2a135c9a112ed065e354826a814f029c68b819706c91bf68018ee105a23eca37bc37504011b7e7bf8fc31e963f040278fbe828713fc52c405f80be050c1e246bd9bf24d8a35bc5632489112622491bc87830f04010468b899e276a027c5ef0126109c9f5804e8ccb160450446199d163f341448fba8c0f22bc00389e11cfd168e2d186ae87d74a741cad3f3117909e6122827886db001c74a8289202d0c7e7f182d11db90a9e1a2835106a6291a13cc6130c3233142ab42299f063a3c1408fee835b15ec2bb8fee8333001c42640db800e3dfc7e682811d15007e1e9841a800f007c12c801f04ae007c2f0801f000e06b40388606800f036c00f858306da0faca4e81ad255a1e34310856f187232a400387530eaa0c1411082290b6a0cc4126940b251a05dc9058199027a2da4163951b065e0a9a114cc4125a60d6ca4e41ad86da036c1f5801f04ae0934a0583950bc201c414f8b1f19520c7c4118279035a08a40cc439581b6001ca05801f049a095c1b6858307d62f842fb8c41072a1a2c39687210f9a14dc2b985e100e228b4151853517be14a232dc5f50fbd191635582f282a71cdc55f40a18142054a06dc01f0bc2036a303c58904b20934972834391720a8a0dfd2e502f9036e00f825700e2036c00f800704b20934151829f01ae06fc2fc860706b20d0a303c01f0b124e2c139856b0a6715bc43d434387d6036c00f8259049a17e42c492e500e20a8c45c864485530f4c20e41bf803e09642c492e501b601c412682a311720db41f586070a66007c12c865a835b0faca4e86b7000d036e00f8259035a0db41f5949d01b630e400f85d7060e2c2497286bc835b036c00f85d71cb9036e00f825706da0faca4e81ad255a1e3406d87530eaa1994654801f000e162412692e52532482c0cc81bf06b20aa20dfc01f0b120fac06d8ca9000e08d41b3867f0022395c1a18b7b252906b61b683eb0cca32a4a4e801f000e162412692e50dbe47141ac80db050e0a9c33f81e3037e06641a181ac8dbf0fac35ec27918a5199600f82570cc91ade8e283590552036a332c01f0cb709342fcd0211cb9) (ReplayFast.packedGroup 6 0x37606e9310925f1e444d942998bf60a62053c017014d23de1ba8b9a855b1d5415647a180721e82023c10b008d235e0148b128287050c52b47a3a7161c462c787110186253c00392e51296434c48543ad81861c442c792e510020eb2389d3d712d50fe62c180f2877b18ec1de83f8867f0cfc4eb47118186102c20888010f46415c8da8e8d0e221c4a400c25704aa0f923d1c0c30822163c20592e526120f9412b824d181a001c00e949d087a0a8c14f88d703de2edc9488c468e2730741748991168223da21fc24f148d0ef61de843e8e230e2c1c48757278516ce20d83c708710eee003894c86a72954550427d800e09f2174c933100224c2164c50d125d065e151890303ee47f2061c197238e4e2c06141d19a2e0742061c19709a20eec47280c30a3e4a4430b861f14aa24b43c582ef252607b42ab86f30dda331412293b30592006c5b683528187502c9f980c30487106c0c5c5f526d5030e0cb84d10776239449b80c315ba1524153930904ae2edc1ef80e5293a0ba2061c21d0a42483c5ef8b35039e1d54061818b031e345c164824305ed0eee1dd851f252229543c582ef252607c4592857582560d7a1ddd40b176e0eec59093330f450eee9f98bde832f502c0cb43538b9a140c1dd83df049e16ca19dc3510fb60cec51b433f957229fc2918ab2865b0d1419d835315f10c8e2fa8d2c832f4e2c0cb421b858e2964162419786460cb410d833f0c3e29543c6873d198a17342718249032d0cfe10d858f1cba500210dc4e306460cb41b984bb0436185c30f872b174619745de421b85f2086c27e8937067e4c2412b83df077226445a087130aea248a10dc41708160dcc2928bc304361c4449b9281020a243c4c8910f16821c4c49d875183c624f2389c00706a63f8a19fc90f0b1e134a196c32306e60cfc82b838b07121d543a981eb03da07bc49b8add0b1e08d472e9309176e0054310800f00260cb42fa82c9003e1c4a19fc4e308160c8c25d858f046a004c82b8c0d07123a3449b8527176e001c0f793fb25020b2448787511322443c4918429067d0c8e19193f3122b074c3258007153a248c34081211e7e3c4c2868c348647312c18684e30d5a0ddc629801d293a24540a6823d0f360a7c191890298a7312c2718bbda612095c1ef84a3112d0ba61bb831f05d22afa1d6cc0d153a2ef41d647a38b1e08d40098937176e1e8c3104c4b89c630345908007162a0a6c623d4e5129130d661a8351068e2a4a61aca1d068a2902618c0fd097130be886904c811f3ef47458f7f1c1e023c7e7498f8bee263c9694c2593922e5c4e84c11a6b2544421d4a3d803a0a7ca4e4109858e0b1408491ee8f470c3416387510f4628f43ed868118210bbe3c5851505dd0a6614c951080f320fc03c81410cbd2c865908c0c98471d545d148fd91fa4152190c3210659307680f942511ad296e52d8e4c983738e471384771c5d305e7dd8fcf059e3eb2608cce11e092c8646e8b21075930367dd8fcf05a63b6a5d8c43908761d5c5d84c0b84061db43ef4c03877618dc21c4bfd86ee0ba43304bfb887210ec02c81a68a0b3cdc872847b21ad02d605a8504887f2bbc21f43f980422bbc1fc496992d226025fcc78b24d12fd61c3879a97cb10c420d49ad879a26b25d8c1ef0aa5245e25f8916853b0a74611829e8b4b1a5c2d2496f83da12e2473c8e709c525a65d8897e91cf239c1864935842639822bac9350aea25a410784290a8625bc5f289209793318c14e4935926a247a4b4c9691235243e5e48f0b211e0b44814433f867e0cf44874be5822621c25c3c20f0a8d14164d48505133925a64d48931055e25a2524ca49170d12b62df84ac97bf14840e94bdd9fce3fc42398fea948f291c1ef4adf95b611d456f43fb80160fea5e6ced71e0e3c3c6fb8a3f1d912f2e251923697932f2477782d320592f2616682cf1e592f1e17f8301113f227c271476b8ed63f5a31ecdf31c1a0b4470f42858c7a0024165828519092f0e0fb81ef03952f062348fe68e9313c4096814502020bda31ec37306ea0cce3a4863d06652ec62218978811f16040474b41932219fc8874afd88620f7a577c0d91a412bb602c843e94ab1d5c5ee492d8eaa2f02400c44312591a6e4008aed0d362d02378cba3096919360b0820089e3004457e44ada40a13c42568aee8b4b1dec32685a48ceb4da403c867506310c96100832514a919ce3788672811f023c1fd4aef8b7e47fa52ecaef176125ae4b58a5c976342cc23990c4975743b485f847721b92e365e3909c94b7296c72584731ca125ae5fc896b09122e324b5cbf912d642f2599c755175529765998bfd218211ac86f4a5794ba141452b466f8de619ba5d5c75d0eca0b9251cc41b0862140a19fca5d067e28e25d1c75d0eca1da41724b8d88e642ba5a7ccf9240122ee5a7860a89f71bd427d470d91761c325bdc5df04b92dde04a80488d6b1df49fe877d0d692dd6662873a96e30034100809d00411aae35592988ec302743b04b6d8026513a16ad51105a92da606180bb197d27060b18315267d26ce35093f88b3316644e089b28b330d2c2cc4aa989522aa232bc01d0cad171e2e3889096cb524483b870920dd27061a689c096bb3f8c7f087051fb9018e0a5806296a7001c7758ed30502399a13ece8b1efe09f47dd406381ba018a565cbbd1de6))) (q (ReplayFast.packedGroup 6 0x159406082ab81060fac15382ab10f61e7c88288df137a0b5600e8edc834b02e4075803b049215b446f938b046a15943cf92bf022a47bc2b680c111be020c1f5840d18b60aac19a87db06760dbc54681a508861daa155c08307d621ec88289bd179a3b720d2c2ab10ed02e62f68115063a02e40758e5d0aca47ec01d8873044a466c07782d51a1a33f406081a4870f22fc27141a5862a0d9c20c8403034a11649dc431d817203ac7c9919b1cba0fac08a82250bda3434215803b01de33f40e4856505aa0e1c17c93a1081a158c8fd808310020d9c1e083670952043c18e84d111ed12a626880468783149c271845916590ece04183eb15ed02e61d980eb23f600ec12481150bda0f0405c8800878308941c383151a1a165c20c40b997f2020c06080b906c21bcc5a583c107bd129e2538c82876703ac8fd88010bda04540758e5d0ace47ec01d824901060fac28f80b90a320ecc11293a123363434271842b07be12a437d43b383920d8404183df076600741e084d508be225a1e0c30d09c6227c15d83c087671c8c37d89b507651276384849d203517ce809870720291746195875d0db651122e7c00701060fac4ee45979a6e17f439c4579836619322b6c7570ebe1cea13ac1f704ea3e222b4d38b07c9154e42f85ce89e7040c9f244b995f61b8210fc0912039020e041821f097213cc077850987fa22e227aca0f143d13ce12b84b981d6087c9c58e5d0ac614243544431886214342858a22887f0b0c16280131abd09de2bb864104ee2dba218cab30a222872156c2ad040902f60b18207009223a405e43f9846e0024574920b0b210e6e39c8b490e810d7e61184b8865313d419490c50afa430a194c5770af2431a175cb9714290b9e540833d14290ace3ae875314250a361b08b9306cd086e9dc8eb304e61be42794105820a544410d4261800e3f720b9c93b12961a640b9890a82ff1ddc2a34173928e1a2c4a5414d800e252a01bc2550047053401b85e107be0f9436484d5060e008c2c7940b1cba08d4007801302e61cdc1ff89f717ca0e6a0b9c6d50ce60d7c36a871f0566225a0a6c0370bc20f9436c86c909aa0f7c0118add0b1e08d43108aa104da003c2fa820327d100de400803700462b9c39289a30b160534458868f26fe239433382491365053601b802315ce1c64392858b02e6135c347937f0ade199c335817f061a0bac0a689650aad05fe01180370b1605cc347866b0cce15bc9bf8ae70e4a1ccc1b98b51071e0ca42b481ef12ca0924a70823482e705cc271828d079a0a34011803715ce1c9438c858b0d1e199c1d6866b0ada268c72e82350836003c09d843116a20b2c64e8471193100de40080370046134426e87a304c223940bf92930f161c8439b83610aa607b417383df06ee16a42c78e5d046a106c0078617078a10c42ab42e784a2185c06587d507f10a1600e87f5293905fe01b802309a213743d1826106d2483c3a98363031e08742908add11ca05fc2ec8d2d188217d44218b4108c60d7a0bfc36306d2063c1bb83df001a0f149c382850fca224c173817f08a50a1611e935884c322c43cc87370b2d00de40085d102e2135c01b843f0e6e0a1401182610c95174621f8285006e0c341bb84e30d5a27dc2e883cd04a2239c2d045d1804600dc21f872d0e420a1418684e30d5a0eb41ef84a3094b502c44b443f850a008c38884d702e2095c01b8023087e187c72e8235122a004c28c89e6887f0f7c011801d04c2527438f840b0e5610fc2524285806e47140b99345050a0a3612b83de850b0dcc25484a30cb905ce18284e2806f20042f9803706c60dd4011879b02e60bfc2e841738be6008c3cd858f051900de01185f30f362b7449b871105fe135c0b981710d5e24dc2c78257176e39742e88aa1006e0a122f9c02306e60be418287a317ea174649b858f04ae188455085f307bd165e56e893706e60be43578abe851b008c5738c410c42076414643bf8c2e0b921d6c01d293a0de410242eb91ce138c18682eb09710ca6182838f12de138a159c01d293a0de44da4261803a52741af846306f2163c1248235032e004c39682608307060c4e2428d80460eb41868bfd24f5098ea4e864a83130ee44af402380461e3c69c85df0ba22b3c0c4839a8047187434685df07be0f942e88235001e2be400980111cba502c30e8023051a098c26b83bf09460c346a382bd1341098ea0584bb08c6225c003894d128e098c49f428d8c3a0be43cb917b058634e4578828d161d008e2ef83df07ca09242e88235001e2be401180130022502c15989270c3a18fc4708679259e165c9ac87e5174649ec1948461113a0ccc4aa8007063d165e1f284e3027615b42cb91f717460a3c519890d16262a8a519cecb164228ca5d1c7e524f60ca44d0c897000e255233cc3bf094619e46a346738ce6118428c89a08cbb225c32e835e973712242389008968f2b8c1b444a5894a0a8a5a0d4511372106a4aac93d128e24fc4a6895512952aa6491893b129a252c3f8890a91c3340c25188e08be717cc5548660964b19f44c848459f76211476d44fb8d6e30b427d4b2180961fca57ccbe709a2238252ec12d27ae30c252cd00708ee405252bc53907b928de52e8baa82872d1c0a149b398b22f1a4b5c5e10dc1152e25d854a8e871d0c5fd404788c6011a196c32d1515) (q (ReplayFast.packedGroup 6 0x110e01c844316da04ba221c44325ce071425d870ba7161c2601c8712888702ec0dc84bb07fa4e2c1888cf916d2110c3d0805b07c111f623e8bc11fd111f6238847d20091bde7ec8fdb08d63f4237ac1c50e8114e692f8087030248dc29c825c8d1700a434546db861a09243a4460f8eaa1d743b2867886231bd40548dd30df21bdc20686db184e2dcc16592e706f20dcc20b949d190a32b463f8c4d194e32442c083110e0e183a37cc20303e21fa237bc6db184e02a46e98b7325ce1bdc98586f9195a31fc1678c848df30b2c00486f9198e32cc6288a3f04aa2d8a36dc0a91ba62dcc36d46f985961d8c3ad873d0e221be4384870b28163762388c00918aa342c66b8a3f04aa2daa37cc6f9059e31e237cc00906ea0de41488311158d1bde6e982cb2616002464e8c2718d60a446e087ab170a095467544f989f2481237ac76d0eb64aba36dcc2703f20dcc0e1877080ab01546e746d796ca410481d8705207d1b4e556874715651aae12286aa80fb00fca2b8593287e2e7c03e937e8ca311c47e245db8f2a4932181c3030916121480543039dca11f4773426789c23e6436b407d8dae1b1c10b84e10da605ec0be830304a607f42c2818f06ea1bdc54d874d0a5a1944348822b04ce0f440fe85db00fa32fc60480a5182229da36bc4e10d8e0c2c37087a502f91b1e18584e11f3228d233ac39714150c9e0c78675064d0a6621c8299087516de36b86c70b6d0e363c6822507191b2659489f083cf083c28784c303cd12c62658bba893f2ccc25841e982d61b22046c86103d2023424f46d98106048c5b646c981062702357c64312e51aa6813938b0d520954667829700451aa6357903304ae40c412a8e2300521aa2357d38b20551aa63458fb88d2715fc45d468b8c8615dc00388d70aba22ea33cc2050ce24b72339c03f27ad18de048914d25e64b7a2ebc7870b96175c5ba46318eaa2cfa2f6c7270e3616ac56b40bd84ae02f22a3cc450a8d17563d4830c8a8f02840e64543a5a25272291cbdd1736296224dd3ef25e62eb2221c07519f10e661b385dd06c5009e1cc802687131d047298b4a85d7061c931428b803a4f2ca4e426b8c622a820f0c67b0dc1043e11b9358817f02fc35489b0817f248c175828b143a0214221849b1442043c1128523071251947b1875514224a742e1814904d602fc179945f0041043e221849b144219cc1458a1d02a2078450a8693021e237c11b823d0bd9126e9d58a150516287417584cb054e4b8a221c673143e0bac1458a1d03c2110c50b849b01aa446c9ca42eb85d6248a19dc13511d90bae1458a1d07d6287c3c084cb042607842a1854710f220841758a150baa494c08788df046e08f419d45d58516287410983eb143e1e042a38a150bc21e1c0428871100e07845cb810f06f2034c46f887d046e284409a93ad1e4e175450c42eb85d64eac510454387d6287c50e81e10886285c24d80d509fe446c50d42eb8f1a0fac50f828b143a07841758a1910a2285c221868a85d70a2c50e83eb143e1e0449a428b92464afc49181b70d1a248c2a18a210516054408f812b0d023bb2145c3eb044e0a2c08783730f32465414bc0850b2d0a2e477892283c31aa43ab862313620a5c1458a170a620bac3398a1f0ef61abc5118923275e134433c8a1909fa18dc34b86e7089e4e9c42d885d10ce21fc0f0925a8d5f26c414b851f0cf30bac4d88297003a1d5c458854d142a13444568a188c6f144c50d42eb8d5218dc510428b85d60a2a31bc9b10a860a5e14b8a1c851718dc50e892301060a2c4d846378eae48e44d88a19003a150c5108923115a3de450a4543836e248a175c3b90a850a5e491828b8516132c175428b87d6287c00e8443142e03547bc8a150516288426788a501f628641dc89cb0cf10a2e1f58a1f0886285c7bc8a150c6618dc042853b003a1db42f084cb0516165c07d8d0f08610a2e50a801d052e288c153828a85d700743578a2127560baa357c01d0eae1a4c50a868b8a4651922a1c7570eca1344478449b943a1a2c1fa8a1b0ce6287c3c08923010627cc42889b10756286410984c50a86113c24d46a98106248a345cc5b12450e9e1fa841b2696300c1d386f48cf313fc50d4523860a0be44d88523142119ce1f589228cdf1df43bb8ab8858b295c1f242c3a7da04aa160c2c3058a006c160466780361f9232fc7570ffd19761ac8a5284e719f492a94cc820f47dc8ff810702f502f6126825916f5017614a805c813b32fc139401782c60494091821704e6005c04e818d017909ce139827118c6197a326d38b006d17f62088352848f4fd4576824683830e140e045ed9362287450894b514411726292874088b31df422c44f5818213d22cbd29d018202e427ac083025512a62ff827088b31e0455a40b984ae02e2215c007152651b45574145828a0c321e0c7870ada19bc5d743bf9a9a0c7219dc00701060fac50f8a21142226c446c8a1c863b13441e242e78e5a1c841df42ab8c822b520d2cf33152902e607593f3017104566028add1201043e00384f5142904163ed833b05cd02e605c80eb0076092404181a5044a4e8417c91c7071e1d4c3ab88df022a17b40778cfd271608d42b28567020a043c1c38800834b02e4075803b049204540d287410b924e2c11a85650555069605c80eb007609240d2938b046a) (ReplayFast.packedGroup 6 0x20c18686b1151e2d8c5ad82d1172902f60bb8255017a015400482cb0af62f840e5902f1721072e165800900aa2d5c35740bd817a05de0bb808503961d6c1b987690ec60eb20e5c0550b6a086a0bbc0550b6a002411b825c817b01541658255235202f45af868b006e31d205ec009052202f402a85b50596080c12a828316d502f6003837506f20dcc8744055859605dc0f881cb18e2309c5e8802d000e2f846e780550f5e02f40f881cb06ea342c1b98333059605dc0f881cb18e22f846e7857f06f20dd4a048d71184e2f440488007033a33c20e5c6f90b7d05de05e81cb017a05dc685825719ad05de00480bd03e20a4400383110ec60dd43ad837906e64b9c531817714ca1cf429283fa83e316646504177817a00241ba837906e60a445328a6314da0ce40bb41cb801207c412b8ca11a16305414881cb01522dcc1668cc683e302f40048c810522072c0548b7319ae2fb41668cb28397001c05e837503e207e41bc83730396299453180bf066e05de68583ff0b7d02f61f685750b6616ec1ff80bd04ae07fc0f8837906e609640bb88e3023e2fb22dfc37906e62c7a2ddc3ed04ae15d4165944317da123c67b45b387da166612b8c808aeb0ff41f643ff810a46a21f6c3ed0152328467782038ec60dd43b682030eb61da41b9825507fe0d847bb865307590fb6650800700120dd41bc8b7317a2331c6138c7105220fb453145438cd64f62036c06d194a182227bc03f02e21b54161860f0db5130e02586b31f6e47cc3e1448d859e0b6a07cc64101f111d63e6921685e30bc4492848d08ea436a24ec899118e152c24590e4853b15dc14e428385060022223ceb31a46111c61944459dba09fc7694397809a0e5a221c4831dbd0fee19b80be877f177c539430f86221e820f4c31103d10bae28382ea85ab02141f240c38a16030a163c0850b8508c601c80c503720c443b74139842a14ec27480832a45029e00880a6822b15dc59d40f38b321fea066c62f07d61e3c11885ab012d030e10984cb17b100ae3b0827080471764079401f8f160fec5f08b9909b648e400f875d14261c84061401fa52207ac28f88b10f1648e41fd84d10c3e4a4c2fb801f022a0b1c01581390036118494980cd11621e2c5f08b9905aa4a4c3ed802285ab19e44f282d4858f0d8439e40239772244a00fc78b2472007c30f929317c22e64163840700460f7c2d48a4d061e256433b84430b7d0c3e30f8be10f16007c163840707be16a4526840f014a4a440f5851f24724a4c0638a3916a215d2163c51f17320fec00f82c72716106a163d293103a02641878a01087a0efc1ef401f8a3e4a4c1fd8b9907a600dc163845b003d0b1e30f8be10f16147c1e982c70de614dc526929103d648e41e684d12526348c052840f26aa26b427b819b12b228b433b8443803a04ac4f743fb976a2eda1dac41725390b1e46088ce848b442c2b98245058d0e9ea6091cc846318bc3c78717006e186c30a8407082a104468a85b31806302c1d38bf304621b3a1d8cb83082e2f0a08acc451d66045420f438f8b161882178c9250a090b6e1d8838f1e8a3bb417882db1e850e3e9f9838f1e0a29440758022864b15ec192438f9e0a095c1c7429d8c82109c8bb829d111d0e3e1c783b194a237fa1cbc091004a0474904438f9dda3d0c1c78e73082a3d1416dc643000e0b6c4a480651842165c782438f9e8602a4003806505b63cb4075864912910b6e16d82f10ca90c961fd8c1885e3095c78242ed8afe1f4a16dc5df05b6092478242db9dda163c7a18a511bfe18fc768804b0b3a1fcc147829125363b6214ec59b1062221442583b10b76130c222421b8eb61db432c41c58dce140438741b183a602fa08ed147105e0134213811d0769049e01c8b6d062207a409340e1a46e0bc204ecb5d093a17ca02ec96913220d34623405180a230bc838405180a2417c23b904880a3443414e4017a7e64e2c028845b038a4b942b2879f00ba03849ac831125ce0ff412a809d002e00e49eb8af2813b06e40e181b1188a02641888039013a040407e86d9165e174204ecc63013a008468d93a9001a277c2ea40e180a24b942b2845b038a4e2c97380e10e124b942b2805108b603843cf805d0372071404c93f3062200e49eb821b05da081c06f82db20410bb6028845b01324b942b2879f00ba06e40d883fd06220e5c12e40e1837206c404c831100721b6400b867480a32c1418881b1038601440708305088600e497285670db21dcc41f804915de473497592e727e607143a086d71322407a14ec473208903862218b050386014414e81b91612471c1c78755062200e42788a09282e138c07083b914b90a7614e82491d19014622192e727e62c140e2938b00720144124817127ae0bb40808523003a0a7c1458543113d0bb6221805102e21eea028c05108862c140dc81b125ca0c4481087dd05da2ddc67c42eda5ce4e2c9f983fd25ca159c58281c50386014481082ed0e8200e49eb8523000e2a2c81a8a5b146e2e34244868b21450bb618881b103721f740e1803916b20c9c18c84ed05da02541924051960a02ec9f983fd062200e458281b10372014412a81c3038a4b9c27686550e821b5c60b800727762ada221c44325ca1c2c12a80728e172c1405d81b903620ff49c583110e1633e400683e08e172c1497381c50e15))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc16d42fb8172001c24d850d05f60be400e8b8b0b9d0bee48582fb127e0d1c7c640b9800e121c1058119017206a428684cb03be04d42a0893b10de1f2c0d5833106aa222c53f91c314e102e6003894714f2001c1f58aaf023205440ce801d025611545588307085630d446f8001049e0da41b080b90de60ffa243c007090e126e4a3808313a1121e003849b090e271224dc50d01060c2c182894b12ae24fa243c50d000e242c1f589d30f0234944388879114e208404089c9060e31dc47c89d488db0f0c549830705f22ac453c84558ef61baa1e1c7811d1206a2187c01d1a1104360b08169061d000e001944302190686111821d01d9059e2c587250c2e0f0c2b9400382ce1154001416788da172c23685d50a6232240d08c9f02ce31a4086848718de11b433583a30946507420e4167978a11b40168166834304342438c6f178a11b42988c890afe19ac0168585090a319c3688c2d0e021c6c393873506e630f42b981a10512126c31b8c650c0231f2298c10d090e31bc335846d0a62327c2e8941f0da217562428c668ba3172c236453188da14c42e5c48b192914c6236857b178a102c6ed8c7c890f11e4236447f85662a841d68ae688db4e2c6514455a5ce04360868c6d178a11542368c6f08fe328c24784f3000511fe0868bc508261152236c4770826328a22acc9508aa322463687050afa04345e2848908fe328c63383d3193e102463e88530c86325a086c45518da32240868c950912328c23f8c6707a60f1c1ea8c9f18d22df44078c96821b31b422a8c89090e319c298810d091e328c20283c718fa0f4c6348d43193e417441d410d98da1154644846d18de15f4298800308e630f4144870719ba31f408682cf1915121e24384831945121e2368c6f0a62101463e85e91a86451c4468265187a11cc243800288e7040c8f0446d88ee328c2368c7d08e6101464a446d88ee328c2988d43107620c42368c6707a6327c1e38c4318d1059e0b391bc88ab31b42e88455194616045e28ddb18fa102c2e544558ba217541e983c7178a327c6348c43106620f4203845518f917566368c67082211fc64a416782ce310a2e8cc6d082e105465185cb8912325203dca4f0f5901d603d807505a5170e949868c8b7f104401b45bb80e24aba2dbc0bd01dd16ce1a38345017d039e0418591006600e407345ab89a24eba282c01d054252721cbcef51df20e5c77b42f18a0a0bc452f82da862f061418b45a9817e083449f450585e2141416d84731e5d169e0958000819b4a1c34640098012033227bc00909ed1666004860e8b2f00242db4591801228222bcc0090cf10a5e00482968aeb00242f6449f8012127a173c00905cd02e600480b8878300241e04571801215e2156c0090559129e00484a68ab700242ad44ad801212b229bc009101514d60048b7084db002413642b380120aca283c00913b513c60048c82892300244fb42e580120b92246c0090df50126004804887ff00245f843fb801226d21f6c00916a10036004800c878700242d443ad801219c21d0c0090cc10de6004862682cb00240b2431580120c521bbc0090b550dd6004859082bf00240af4373801214da19cc0090a690cde00491e48477002411d42078012081a102c00904090806004820083f3122c0fc4329867a0002084c109245507ce00481f2859b0b342464311841652aa169c009042e281a15bc2b7164d0b2e00485370b4e097215dcff105a63f42116c3291f963d2c7e78fbd1d163eb47e68f7f045a16741c9802d074a198c2f591ce8563135c231429985be45ea146c45309210a0e3358ba884cb0a2489f421b82e24f5a0ffc0090b061b2c36085cb0cc22b3413641cba54a13c20dcc0090072005c04180d1025a04ac0dc820682ef4d546918298800300049c58f068003072c6fb824b1dba05dc78881ff1e1e190c764857f00023b5c7cf8883228644a4132400183fe3c3c76e8ec90b3a05dc78886430afe3e7c57a89731106221c7358001225245a468c88b5051e080e2f1879e83ff072c12c8df683973c2c0bb8f110afe22a44149169105a1fdc76e8647039507e624482da8397001c0bb8f11056245d45d0828f1dae348c78441779dba00740bb8007082e102c2088e6b1e123c1c0168091015e1efc4168ac51e1e072c00493630b020b6c39882b304762b9a0e5c177082e39ac2088f07005a3b742058f090122001c05787bf105a2b142ef8f0e82ef05dc0e580851b71072e0bb8edd03963c320f8c4390741072e0038415080e074c05f85070a1a14444a28947078625320bbcef101c700dc04280d50b1615c206ac0090b2d00ae004802a819f168458340558012038ca2185970012510c01d8cfd01a607bc0fb930b23f6397402a8563019e1642068c0d525ce034206ad2e70012038c2cb40d1801207bc01d8cfd0202034407180d501a607dc9c58e5d07fa01542b1859122ce472a067c0e307be035491b91670576030414640bd817a001c00482490076038c06a80d3019e07bc0fb80832716510c72e824d0ac616441f283df17961b14426943f112d02f601d8e8300ab038c9858009052e0972004d38b017a320412a80bd001201542ce82cb0af60ddc1b98b610096226c9ee88c8817b1db43ad80550b6a02f4054831102ee4fcc329825516e60024165876306ee1da41b983ad2886) (ReplayFast.packedGroup 6 0xf2408e8ef480d3000c77985b500d23b6a001c00301623c043248eda816302c478193091bea0934763802f205e160416d40b18006191c76d4003800637d40588f030746096412582031e01000e0588f031db6000c1e18e6881af0fb401140b180064fcc7344003800637d417b8f0101523b6c07583251daa035c7818a3101610c962ac82910161035e003808b0c3a2522058c24d1d8d022e2ef8bb680070bdc780802d01520e8c5f593091e0615fc76d800705da3b549b186930d7a11249988825105a20a42ae855f0bca179c212800b011620bc3df916907a21f9c058860d1dea3bec1078777076e125c06b8499092a000a17bc32526120bdc78143259bea3b6c003832485ef0bdc6fa868b1db50bde30185b5010a3b6c32a82f684073bcc3208ec70b3a080c57a8e6884073b1c2ce8ef30c823b6c3f08989110e0a3c14891691daa080c45a429d8e4a081213bc5630ad61aaa0f8c0691bea3be4780800707960f540428ef51dfa09dc78184071dee00740f842778c92001c5b7829d11123bdc42784051dfe14f42254069872e19547808ef90c92001c4a483971e063c040328ef9000e03ac0608413081202fc77f8ef700d214442f482771de90e5e7808ef90c92001c20a84071cd23bdc1cb80910c1201b43dc88851096170422584cf078e3bf2034c069010a03ac7808df5078e3bcc34593f31e0501a67808ef90c92021407583eb000e3bf4a2182db12d61acc55a402f84b237d41268ec700963b6c2e685df0b0a01a4781802f1dfa0f4c1d78ef280d3012c9f98e69004a01a43d6914322520fa476a8bb7149a00741f643e9800e50b4148945c805f09646fa824d1d8e012c1f48ef3005e2f548de43e984b237d41268ec7009617842c283c92a663bd477d83e9106e1ed4a218fb71cd10f0e345930b1e010e262208427186e20ca1aec12b05b50c6634182da85f7020c4a442f7800e2522178c1190a1a0f0a139c4c904e503868b383c50b5a0382173c137298d09ee314917684f3118c55e917a84c700fc6bd80ab025d039e041812b0432039a11fc4f1118908ce1818edf09023fa2087c10f127508c64a5893b021e251a116d2510a4d085618c832c83d3085449f41cd847e06320e5c16302d60c540f4823100b233e20ddc7950b7506ae08b83470001057e72e860682931a3c3518301029212e20a7c3f712bd05262f0931281773f245418fba815702ac05d87310e664b9c595408d82c20632001c0030119035e0018880817702aca2182f68157149406b80ab01764b248e28149029e1d045228c3f06ba06ac21f949d13dd053e05580d702be052405d82e701564b248e2861d2939052606b80ab01764b248e281490b1e4e2c0a7949d003a09e4309855b166a2b020afd2fb06ba20740e9414f81ae192a0a4c0d701564b248e28741148a30fc9c581ab04c5035e05580bb2592471406b940b0e8229140a7835d27164b9411982870ace20fc0dd81490396057a0ddd2e50ac616240dd81b3293a0dd4116415f89da213206bc7890bbe4c144fd40ab839a09ec29280bb02be30fc05580d7053d02ae05d827b0a4a07340af87411d660bc403a82170156151a178c1c305bf4e2c21041cd84f6085c292818f25f60d7413482df039e440467c415f85e20bec178827b042e149405d87650eae1d7c52a81cd038606cc09181251792318c11f837102be012429c8b0b12b50736292827b01764fcc03ac217039a365c0fb807524150bee13d80bb1206035e150823f03fa035c0438b4e85e309ec10b85250bee23048e480a12816073213dc525017609ec3ab8c3f0c6a295416f82f126665504a05854685e302ec13d85250eae0b7c61f801d28160b9a13dc52504f60bc42e9889085e3187413d42df8de62e9a13dc2df04f60bc40e182f78a4a4e2c21142f1817614949c58aca85cf3f3c76d82d1087e3eb216fc27b06ba1494949890304820b7ca05861f05ce28b427182f085bf09ec6a2849084f702ec29292c90e8224b43d185e10db907e63c492b0835712342e382dc817702ec3c4825705be4c1432940bba716092412b825503f206ac8e292930e020b7c29285c9148a30fc1ae841908463acc04d803b1cba0a7c05d856508ae0bec18682f722e2447413d840285f7095c12a82ff087e1bf4502863d121a2a8c0a2c6410052045205dc0bb16d2051216fd2c90c9907e6964864d271606ac96491c5049214940fc828b0c9507e661f829f0546035c1c441ab835614940a78dd30845077e09282d28357374c9648036835313fc4a2415995be27fc56d414f83861bd2068c0d1002d044e2a58899093a07e479b410f8efa242c2678213026a1a64087811310e22a1427e814f129a471405f811702ae53e43e0867b10061d9c96c94ba829f2a1427e82df115e140405f89450cba1d42089c77d099e084c089410f927e053c4a6877d099e084c089881b10e2494c3c2810f0f12187432b414f8d32133c533410f8a762524a4e8c47021e236205cc00701720bec1058119029e251c0d4850d099615040ef886f0f9606ac17c8347127d053e05c82f907d60bec08c820b02a202e400e800706022e2c63b842b0a1a1504445887110de2a5423687c50f961f5c054815900ca45040ce815102320cc422a801d000e0a9c44587e3150247f437982bd029e2f3c06a4455800e2c6c8e1812b0d1a)) (q (ReplayFast.packedGroup 6 0x20c08f89c484371dfc3bd8a9484071de421a8b78839f087429081ce83ff510c14b41f3822e04d434c82b926e20c420f8c18526d906c608884fd034606c20ddc00700333f0c0dd8257003104b601f821a80fb040c3358262803340049c580188037164c27b40198b6a0f7c1f28fe503e23b8401f8019200611dc7fd821b1f85006601f85430b2601f409685991ff613dc00d801901fe03f4426847104ba4fd47ff81f3015633fc393812b02d60dc20f9c6910d1a19a436686e311660eb20f8c5b507ca3f94247847920063fec1418fc2825b04bc09681d5815650da0ddc2551f8506a658b905483431cc40ff8ae68177193439990570e66185c05d861f032f185c5ff857303aa042a05dd355293a1cc40bb861f0cda476405d8bb108762d0c0fe86450e861cbc5418728817705dc8ec9355293a1c943988407081e0fd40cb92390175065e055803704fa01da0c9c37703e5042e38c829c81d303a46e9803681d313d494e409787be291c9fa408f8c3a03a439b872b0e62185c30f8411012e042c3d1808f01bb021c1f2408f8e6e1cc439580e90c2e187c04b861d02161e8c61485250822105c205851f09ae03740478193293a021c523825c83273eec09c8fc2811f1f7c21e84392a2252741e7808e81bb1cdc398872b01d2185c30f80970c3a042c3d18c290a4a104420b840b0a3e00747de8fc11f763f0c745898d26c620948a38139084a10f406e8bff14d63dfc4c792d3010e442c12e413985d2311c1a5896882171cc439580e90c2e187c04b85250822147c041808505aa04ac1c3852881d3187439587370e62178407483cd02160ed43d18c290c2e102c0118339049a065c58f898f0dbd04760958ce10005042e07483d9082212ec39585e10b6a1cdc39886030c4614940858083071a04ac0018ce1137a00740418545042213a44b3820d0b5616944db410b8f4600740a88e0f1f7a19947e740e98e561c7c1b985e10b061cdc39884fd0c0601cc01880e90eca188c2f8852502161e8c00e811d1852104409c8a6109420cac1b78a98827316d40c9813903520d040d08b1c83532c447e19229034323d44b4413982722fdc52041938a8a04e45fb8930821703a42928623006201cc2f085b50e6e180c041838d0fde218c274801d0a8903a601880730bc21cac38f858301d2020c4fe861705c903a639585e10e6e1cc43d18087095e10441ee84ad14c1023e13e808e81af04ac001408b854e1ae203bc12b00ed01fe5578a9529862ada03bd53b000501ce03b8e3100e64e3203bc08b00ee4fcc834407780fe411c2bf807720ce09348178f5c80ff022c03f807720ce0f24827824d1eba167c0268fc7011641543238c010fe63e54064c28f01d1022e9c59047019241a403b9067049a3d7481782391f8e16044c9801d20d6022c2fb80d681933f1c03b90670bbe415494e802e80ef01dc82a80c920d216d47e38655005d03269938f5d0b6a019403b83e507c6101c03085b1006201cc5378947075210448328c07035102c6a058002814f00942bb82aa80ff1054834407780ee3a8c0398e5c80ef02148b64069823e169a02fc1eb0ee100f6085952c806328bc01e805f00d215343c5803080d3017c2df803d807a01dc034855517ce007484681ed0c5a18ac60987950c3610441f285af0de201fc0d08a2a80d32ed402f8a2f007a01dc3708391014e01a41f240a7810e017c517803d00ee1b841c880b080d31044750806880ef00f403b86e504b901de5da803d04960f8c1f2806100ee10445818ae680ef162c01e892717ce15543ca85db074233340d381ed0cda191201ec03d00bf0ed422e403d807a104401b85df176a28bc8da85e100be02c40438afe80bf2ed42c185df154231048da86210bea1f7c01e8411006e105c49b8a2f15ce0324308875500be07d408e87a306ca029c0c9946100ee12d41628a4b047d047604391d480bf2b7410083690f46021c02f40c995ce088c5f487a2807b2ed451791b515c22c0c2ef893706d2493c3d14031806e10444588ae1160602c401b8411160622c408e8ae1007a101c2c685df211a18543ca92d517ce0f541e384d1006207ac3168901037609bc333846101921a3468141bb86d20c841998fd71fbe3f4c7c08fd50712384208ec03708222b842c6826b0162177c5f3403d806e104401e88b1023900f60038431007a07c418282f9060e2aa201ec037000e02fc00e8411037600f468489d91aba0eea0ddc01d293a2b440dd41f1806e101c21e8007017e0074301893f129a02e465b8c470cfa2b444a541bb800e05344a384c911a224fa08ec03708222c0c0dd8ae101632b9c034c3690f4500f6182812a805f001c323894880073be40018ef3005e39a401e84091ded00f60018ef300d2161c0178e69007a0f9c0588eff082a0f5c1e98f0302fa3bf41e4853d1dea109c08e85e10d922ed40f8870505b630b42348efa83e327d42668b30823b03748c38439176210ec0108bff03ee07f455d88230a5627f2058c0031de600bc2098e6880d33b6c00181f11de500be0018ef3005e07c476d402f805e37d400183d71de500be0018ef30162101c0348f011e06047401782da823b3b6c32380b100063bcc2028eff000e02a494e80250afa1c144f48ed50c020294138894903f22532058cedb000e01a47808ef7012218243db80031de6) (q (ReplayFast.packedGroup 6 0x2a5435f91c7156a0d640f18a86813b2adc03c8aaf018e145c55586e7011a02744e984fd0d062012063c08d013a274c55b80bf018e25240468079155e06dc18640c794f601e455786bf0fe22ad204ec4fd156e01e4557808315c60c2c18285a9034a2ad454a867f09b21b9c7b9408d80f22abc1c8808d05c22522046c079155e0e4454a8151011a02fc08c8003007e03b409480fd01fe027425d84db09a21654552869b156e20e40638a02813b054403984cd12da27e455a408d80f22abc53d8ae3013a2ad42f0808c813b01e45578391152a02ac55b8ae313a621ac40d88a70d322d9a046c92f09b625b4039407980f21ac404680df1291023604e8a9480f3023455a84590992033c03c8a95060a0be44e98a9114f5033e17d8ab5013a2a5404689d3129210dc5c9833105c62ada04fc0051291027603c808d8a1a142c03dc07b017d01e603c808d097a2a92046c07902ba01e429d86a10996274c04188f5188e02341b54079a31e01e4a17408d8a760deca4e81731f1a16cc044c34900f702ac55b4079a31e02ac2d9406d8b662a52035c18b006f10e43b2875700d610e4036938b006e02ac21d8737176207dc93580d9173a07e2036c06d0b1a17f2036c03700da033c2d087a3010e0f7a036c567126e023c1a9406b8b1e09b202dc2eb0e960b9202cc2cd063d0036041805900d616fc9c58059061602ac3468123024a058403581b527ca016c182816d05fe05c41fe821702a20f84006853519f20c9c3038089065a3abc75a806d1c9101ae02c80e900d60ff432a406b80d6016c02c830502c20c2c091812515c6085c04180ab0d1a01e4a4e809d003226445778201021a114c13a860712a901e602c81610246049410b8c63011a0734146406b81d2016202dc05902d206cc0b6817107fa085c02d809f19f200341f1405b838e070ca0582de80b3048c092821700b2016c63187b1232a071c0e183590eae0a84759938b260e108202dc05b07fa4e2c06e405b80b21ec402d812300b20d64972856714d1016e10b81b302de0ff4972856300b50166363805880b70dd412e40598156016c02c868d0d02502c83b405ba816016c0358163027e01641fe80830caa23747e6406b80b6021c1fe938b07c1016602d808701561a341fe805900f201cc04181510d06414471c90750aee01ac01280171d5501ae02691f500d612fc03d407985ee016402d808701561a340e583fd0d06414471c90751d56203c7e740598156020c4c280ab15c6020c4d48079099202ac30182f700b60ff40398163027e06040c680730396049410b808300b20b6467c809f03be07440c884fd11d603ea0efc1c7083d06460e884fd231e2b6410a418d842e016c0b1813f05ee180c055868d07fa0494041837905a6114c8118c170caa23aa0c0c05b00e6058c09f80ab02460494571808315de01240c8932d11d602d407d40798156020c4d7405b810e085c0c0808705ce058c188827703be06349119299078a1a9c02d807883bf048c092806103be48da188c2e702c60bdc0e693f485ef021c176c3fd04b90b9e04383fd15d609740918125246e0ef49fa41df95de077a0c6c123024a2bbc46d82d2827f04fc0c64215866208520e0d287073505960b281c081cf0b8407341f1867a07c20d8c0a90361064e392819285cb130417341cb8106072a140c02d05010a760fe829c85c300142e7427785fe09da140c28105d90b162c2857485570f3457c416982d215c214ec1ed094d00ce0199306852f24dc56e839c84fb13740be42738b6e03aa138c4db006109be268803084d70d8c055836084c701cc242800284b711f4803900b08d63faa11fc5e107c904ce099949c847302ac095421d95ce1e8a100c16102d208020fcc41b083a023c293413589aa0f12079c0290afe3ea206fc3eb27562ad206ad53b06b902e609980f301720074183830505f20014003868d1d5e31dc06a8c4702e610f49ac80df2236138c12786d307ca101487240d5800e31dc757833f01aa251c003866f0a1614fc438886f0f8a229c450850b000e04d419d8bd313a904d60038a7b14fa190c4884133800a04cc54e830b01ce0c040c2813501a602e412d83ba83d302ac1dd4133800a04cc05c83ba830b001c49d4133800a034c45b813282e72c546234133800a001c49f40f38172001400385b504a217849ac8c4701a9039e003890a81ab001c4a3800701aa0be4182833f0a1605ca06ac00707762a740f4827281730014124935903f2001c05580bf188e02e2069c007128d02de170887080ff001c4a5890b1292251c9c7893a800b00740418b8b11be01fc002824f23360c32002c083000e08e4002407f803a49d446f8241000a021403f80ab000e020c03b407f81aa141c5664005a556001400e8b8b01060c340428005000e007446f8b9907d623bc7b680bf016e12ec03f824d277502de0418c7700e5001600380b7010623bc4e889d70a164eac4e483eb13a61dd410e801d010a3db407580bf01e602a406989cd144a2cf47b88005139e21c40c2885d138e35242268bb281a7020c4e880d309ce0eca069c0bf2a7604ca05bc0d301ce007446f8b99000e02147b680bf023208fc8cc8007017e04649d58f29016d08fe1288002816f0fac5578a95016e2ada11cc0ab00ed087600e88df01a6092410e80e70005087600e8b8b000e) (ReplayFast.packedGroup 6 0x747d1829f0522397400c8007253a24e20c4c603003242a432a807a830f410c00c8603000e22f412b8ac900ad06069dd8976813b02744b84075801a01d20b9c11f063105b63a683bf13b101fe183807e82d3095c5aa4161983e0a7a0afc917123d05762b786690cda48720a5c4c1099a266207ac6330fbd033637f8a96811302e403f949c80e302e43cf406d8ade0fdc0c4405f8b0a0f3402f80230cda15bc1e980c30da2095ca2192e508461a3472c82c500e22112011c14f0045017e02f80f507a6030c2ef806d0da21614066868d0f1a14dc00e92ad05860064623815f1cb2022208bc2e90fb2045c001405f8da2017c2e180f50bbe01b436884bb0cf616d40ae910f12d2311c42086bb000e0d141be405f81ea030c2ef806d0da2161433d85b500be052c03680f502b9017e347868d145219a4336851f2522017c39f415d8bbe093451e8018829712ec887896905d2311c1068007125103d606183d301ea510c20e40f581ea1b44149945881eb30ac1e983cd018603d209fc74b0d6903d620c842302ee0b5a036c0f5257e0f3404186d10b0a1a3c98684e30cd62aec1af81ed00d904de2ef80c31c6e38b47078129800e191c0344125825605ac10341238b8a08ea089c1bb00ad043e0069200806f0ee401b410d866203ec39e41078062137426d87a281ff17dc01540fd821e252a07dc1050de60a9a076c6ef0dda14745bf40e98f0e175c5a240e382562794001407f800e02fc17c807e819f033c06fd38b01c5033e984938b01be2e6407483e50186177c19180ed0f46033c20d94510225033e9c580ce81db163c0df40d59d5e0352074d38b0156023c4f6878d255a04ac08940e180c21e5c32c8d39249a03840d340df847e25ac1d485b881b3168457240cf81c646d4067840b011e03640e38e8c81b3149c09593bd279a08841b38937165a040c08384012345033e0678737236a102c07180d90c2a0efc30d85dd0f2e0c3c2939195145607ac27d40d981c6033c8da80d9047e1e944b540d98e6e0cc420584fd0c062b9c515800700ae12bc5cc8c77163253944a5843d12160eeca69867d0eb1033e071808f16aa14bc21b93bd0439031e18182331fd5030e2ef81a127164b9c06185a1003a19ac0ac40c38bbe178457387250a6d028e2b2856f0bea257a04fc92b11e624ca04ed10712e9023601f8b9f001a50fa044d3e702b102065248b2280f7190c03cc00700d101b60a580a3058e2fba02dc00d025d015e17d89d300f62a9403c8aaf0426015c3be8e6080af01ec55282fb13a601e455784c5026e2ad40368793010202fc0448ab7011a2a1c1ad809d09fa1464555818700ae487c438886d10ba219402d409d8de602fc17d89d300f62a9439e8685023e04ac0cd845f191a2aaa046c081017e01ec55282fb13a601e455784c5042604dc08b929f156a020405f833d011a1d14036881103e20c5c15b8a7a811b020405f82fb13a601e42588aae8113020405f8079155e01ec55282fb13a613141aa406d811a01b40448a94811b2a5403d8aa505f6274c03c8aaf098a01a4908806d0156142c55b406d80f22abc05f850d152a01ec55282fb13a61314034806d242101e603c8ab7013a2ad469986bf160602fc0d28a950a260234555409d80f22adc17d89d300f62a9404e8a950f3222c490784fd0a2602fc5558119089e19f442a409d80f62a9417d89d300d222b2046c77900d20bec4e9820b0702207c40a881b10ba01ec02d8aa480f701ec17d89d280f701ec040d2c9129101ee03d8081034a054404f408180f62adc0a88081011a0bf455a867f0d1a0352046c08114f602341838ab4811b01ec55b87f1017d02061c88aaf017e01ec55b80c3099621c43e28857035e0cec47d8ab514f6113426a915e80f702fc03c8aaf11162a540a88077060e054403b80bf00f22abc4458a950996045c1058ab508b21a049e882f914f501e695f894880d3007403c8aaf0102027417f82f913a62a5403d8aa50d5a02342d980c70f160814379836100d1031e040809d05f22a5404685b305fe274c04fc36900d1023603d8aa500f22abc2688a2e80f7020404e82f9152a0bfc4e98211011a2ad434b84c700f502760468ab500f22abc1c88a95013e52741708211013a031c552869700f70ad43f6807a818f01e4557809d09a201ca04ec079155e0e4404f949d05c25314046c079155e02041808bda810301e4557808d013a4a4c06791c7152a020418589d30b6601a2040c09d01b21bcc03c8aaf019e471c54a8ab50efe4a4c05f820d0b660204063881f0a2a1f3c9be8aaa81b32ad403c8aaf013a4a4c05f80cf238e2a54106808d14f60dbc54388cb061a206c40b82b90106201c40689bb062608dc12f8a3c819f01e4557809d252602fc53d80cf152a4b1c35f835b13a62ad454381f3129212ec46640cf866201e4557809d252602fc3c5801d06f608341b086f3040a031c27e8515155604845c087c90f96219440c837f11961d1455a82eb0d422a92063c01d00f22abc04e878b040a1a5494980bf041a0dec04680c7156a0c3495a84bb0d02323a063c01d0f1608141ff83fb0d3e1a745a58b890fa2163c0f7801529390276063809d011a01e45578b0305f60c32063c09d156e29ec03c8aaf189e4b1c35f91c70976274c55a82af03c651da04ecab714f601e455780c7013a)))) (q (q (ReplayFast.packedGroup 6 0x502c7e64273823e0592136c00913b1098639980ab01a20d4409092e70001046e7948ee91476006204ec90502350016002809c825300140944231800a08c2037c00500dd03f600280fc822f001408b425f800a0b2203fc00500fd041e0028106806f001401b4133800a04ca071c00501c5049e002812680d700140354243800a534a069c00501a50176002805c830b00140c24139800a04e20cfc005033d08fe0028a3c8177001405d423b800a16a2119c0050a0908b6002828a845300145924227800a0a12112c00515510536002814c843b00144b4421b800a1e8a10cc0050775085600287d8841b00145b64143800a050a105c0051321081e00282e8840b00144f24201800a2fda0ffc005188d07e6002949c83e7001454e41f1800a4dea0f4c005221d078e002891c83bf00144a641d3800a251a0e8c00512150736002893e839700144a541c9800a24ea0e1c005127906fe0028938837700144a041b7800a262a0dac00512f106ce0028920836300144d341af800a26520d4c005132d068e00289a4834300144c0419d800a25120c1c00512850596002891a82bf00144d7414b800a24aa077c005121103460028930818300144d540bd800a244a057c00512f502a6002897e812300144c14085800a266a041c005130901de002899c80ab25f4002c0a927162e6404883eb01060154126843701e2021403b83eb000a10ac048800700d2191c17085e1015e068c2c084cf20ee017c0394085810a3d2c7e68a311c1d020e02a808307d6015c21b809101a2021408982731f760d5c1a682191485020e04883eb01a20e0a03bd29d010a089c07780bd0106030403b41438296057a04fc78f08cd027604f809d02420ca2096c143181903ae9c580011fb612147e8404d8b164de45ff810a803738940758e41009a000400d812d169a3922026ce25091e013472440eb88d612142418e3f000201f472440c581d6031470880070bbe01a2075c02f1c4a037c72380b500f63842062ce3d1c22191c72380df1c4902562ef80b4802f0154a21803b002e4e2c72e8567028601c49b7864b1456225c0e4829d018a02540b28314811301c40a18e5d0ace4e2c02a80170076510c04483850c9628ac44b81c9053a0c5406240898e0201c4a21938b00aa005c0754071828639742b28055002e0e5401d94430112060c89b845b00e22b8c0b980e6830702243808395000e01a40a1824926164fcc02a8017288628f4182830705f2053433f80d506b210fc3549485030502260a18249072a01540ce8a3d07760c1418380ab250e02220a1d30b27e60e540a18007277601a20cec05503d2116a0a2d07700f641d20a1c055002e4e2ca21896282530eec33f814c81d73e4c325405587d602140488b9900aa1c0407581ff0f664e2c089c0d101e23f2c7e681451c1d03c682581291f790346003911900d102be0428e37205e3d7a048c091015302140ff80ea80ab02140758085018201548c68368812302140758085012202a400c80af00aa034421b82e10352017c1e9829a815302a4042809107d600640778007000a08641128227017e0b84178842a815f2e649dd409187d6044a026c479090a38fc1418e40805f4e2c017909f009a4fcc758404d833a42247ef908b210200bc84f80070012050c02680a9005a024420d80af011e1edc5db9143228e3e8453580f1084a109c14890871ed248dc1378c46833b3f7c017909f081e102c758909b000e06c4a0580008287037c84f802fa11601347ef80b5005d01369c59081009a3da40428e45173228c484f404d82862e64042909f009a39120a1c0851c8a019407580652102422c5cc909f07be0b542068143084a154c5c7414397962ce2026d081075e013484385b1008a002c2bf88a9104a451c01486032112106420e85e907e203041f784e5084a0b5418e85270e02154c59b4135800e08a2037c06f251e280205ac0090ca9025e0048242811700243104075a716030c9c683de8013177c1ca89272716185430e861b01be04d4004951709c2135c9e6895d010e0f7c91b85b10ae6022c04b840b07ea01d40a180df06d20a9c81d408ba79a18741f580df254a0504a0582bd021e22e4928822d028602d2004d309026a4e2c30a861d0c36037c5bd83df0b62018400482ab011504d69c580e1a6120f9205ac95506ca0ccc130408b8bbe022c20883e503420f7a045c0df072a177c12e86150c3a186c9c5823528160f7c00785b10ae602d4045852f11fe0384885839881170da415380012076022c74e8007036102d630a861b0bbe037c12e938b07be16c42b98235001e0e5420d940b0c3a074c2ee8363016a0fd448393b8816b037c9c585df072a067409a861d07d602d209acfc91d4a412426f906c80130f342b980090269068627184ab079a0e1c06f8b7b0c2a187430d83eb034208f40d78007046106be06f8fbd1f8a11dc4b081a7a5ce3f3a0d0cc2316f616c42b98061066e2f8c972910b073214bc19681a0834b38a42138e2a8347001c41541a188ea00020cdc2a7031e0cb20c8cac3115237920c6d0171c3a3d5c5478fee83171e0c10d8a968313158c9724187a716061c0c490ab01be410a0c3c24d030e062485580df1069061e00c80070bbe095c2c4818b2616061c75b853321561884055808f017e429c0d1940b1e29062e2c48f6f0032) (q (ReplayFast.packedGroup 6 0x234a01ec033010e2bfc8ea817d04ba22540c4837480673e6401992ad0ea601bc9de801d009e00f40b082a104a607dc0fe88b9021e00fc1b38b9f065d00f62ef803300de086400382fb1872053402f84bb255a1d549de85b5025201440a082f3007a040401f805a80a30e441218331002a001c35d9077085222ac32380bf10ea54541ac817f0e0607240eb81c2809f12ec0198c3900de4ef41c880070bbe0bec0278359017e01440a6824308520862028c3fd003a021c1268342809f00cc03793bd009e00341b3404f9d6600cc1c88015010e093445c91eb01320aa201ed2ad0eaa2124129928c806700cc04385088067177c0fc801d049a0a8a00fc20f03a5003e007803d0062002449b801f177e00cc13884e1041608540958172806700c401984dd002900ce0078009126e2efc00f803d01be04ac10d811707220da200fc01f15c6005200fc00f001224dc5df803d003e34cc1058215281605ca00fc00f001224dc5df803d271600c406f860304360cc400f820b03fe0854104818c803f13442908acb23fe0142007c015252207b40f5861f01be023c027878b074e4a4c9c5800927e64c1c9c6800f0022004c00f850305de2c041b0877122f6032c019404f802a1c64018858b0f16037c983938d0596003c18e804e80ab00240838014808f152420d4037801200da01ec03d008e00c400480df002a136c00c839103e61a0482d40478062011c0c9801d0031013e2c58074807b4c2400480df002a00641c8823f006f007c5db403381be0e84a19824505e900c60188015802a006401b8033008e005400480550b060f342cb8323188200f40f482291fea3fe47c5804f049a3d6202ac58f006e00cc00a800901be188462080550bea09741e786de80ab4e2c02a805d04960f7a02ec0370066011c00a938b1796129202ac00900662a846208037008e00549c58add01be00f41dc81b124be0f3c0f781fd048e015427184b708c64b9444b405581be502c57440478012162c23f403d80d6028c1c74033807a037c04780152716017405580370066106c09382610c9500ce01e80090346017402a80152716037c04780690152317440f88150696080401b860307ce00cc0b284d7035e230c03b83f5010e06dc31289bf0b6a528c4ae4033807a00240d1805d00aa00549c580df011e01a40548c5d103e1f3c1a58037023200cc0db8047189201da019c055007a046400481a300ba00549c580df011e01a40548c5d103e211c40d87c50696080430f80370976180c31289bf0b6a01b41d583df00ea00cc325406d8012068c312842f03ca055a034c0df00d9015601e80ab01a100f606f808f002a4e2c02e80ab006e12ec004803d00aa01a4103814b008e097c53a404781560fd494483091b1a0654a15804680d3005400c405581be023c00a938b00d900f606f8015015600dc01e812700aa27b40964055802a02ac01e8019006e049c06f808f2716017425d8009085a192c0ac8069043900f600a805d006e037c047938b015612ec286842d00aa00f405e811902563b9a02ac50d041e037c047938b0976002430184e109ae01bc0d080af0122193c54281b510da219420d83e707ea230c02a406f8f1a46ea036c78d237600f202ec0370976002402b81d30f0202ac05f921f10da2194301820f002a193c0dd80df2716023c02e841b024e192c0ac80698176036202ec1d30a1a0f9c1fa819d118613ac0c1844d09aa135c1dc8cf30461011e291864b281a049c98b403d8156037c4f68688802b001c0e9801503a2084c01b84bb0b1e00f405f811901be02c201ec0070012037c30180ab0c4231040ef82a5033a07141988e8d28160ec411940158012001c03480370976180c27084d7010e163c0e581d303061dec34b803d15ba24dc31081df0cfa0054152870d033900560038603017e00540f383310f6100f600380ab017e14345d2800728fa073200ac00903f2037c2c78015281622e201bc0df006e502c2574037806e037c01e896b000e31dc06f8072807b4e2c06180e080734b9c2574037801200649c58037019e00e4055893700ba00f428d8047145648140e386f6808f0024055893717ad00f600480ab126e2b7412d894f018e00f4159895909f100e6004938b008e103c20b820d04b6253c0638465056600e403740478032002401b80cf040e080409c821d03fe037c301804700da023c1059509103222843fc85e103d101b69c580c3129d011e00c8009019e081c1008139043a07fc9c583db008e096c4a782b30cd6059c14b40478012037c30184fd011e082ca84881911421fe438a81e103d100de9c5804700da00dc4a780d98012162c573866b032d00de03680472716002406f808f081624dc573803723fe28aa036c047019e4e2c00480df00da023c2058ae700d628ac06c83e5010e0024573821b038e0da206cc00915ce037c2c18d2d01ea0f440ec86a515fe149c0e3821a80db4e2c12d4047a716011c12d80df12d6037c047816c808f033c00480df00da023c2058937087a036427387df23fe117c8fb81ef03fa146c07f804706ca0ccc075406d81be25ac004858b056602ec1c7866b0bea01b431c41b180121884550865a81770024342871902ce02ea0c6c18d0362001c4f5418d84ce09cc358809503461814003827501be095412b938b0492063213ac0070006) (ReplayFast.packedGroup 6 0x97411e823724e606149cc8699030607344048803042221843e388a30ffa4e9c23d912a806f002c9c5858f04ba00a400a83df007a52dc2d8841b006e17d457e839f01ca022c12386ed0f16155a01cc0150722054c02a4029a7e64e2c005802d0076006405280291d063f3a014c70701123eea013c9770017002c013938b1c25009e014800b01be00b42bb80190c82092401c938b03723d3ca218e5d1dbe3e7c2de8ff10aca220c147879f1f06009c54f403981be00b400c824927163d3c0538e8e8053002c9c58fec8017037c01684bb0afe002c12480ae8017006406f802d0c8209240059443037200a470084511be500a60148869022a3d6404487071e99002e00c86410afe02c4903802910d220b441381151cee1efc44285c118321af40058429007102c670089871bc502be70d902f1ea902b640989e0812b025407840a9812a0512052c0950225027e04a813280f3025403c4057812a015a04cc095044d024e04a81fe812302540fc408f812a07ca040c09506dd01fe04a81e280fb02540d4407b812a0682037c095018101a6320802c80c7025400f8057017204cc1218b0905f203f202dc095003e01fc099405980b2095c1268279112d016612b89ee804f167489480271a620a647f340519f9e4e2c7f88051203215ec16d82551c3e09247ac804b023e2322028c2571f9d01361208572808b0a246f1402d9f9a00b412b9016805b3f34124938b035a00b47f78e1d205e3d5a016c2551f990086010938b1c4d008671680211c6e0164034804d1c72160400a839300b6102c7038e2b045e17bc04984170a263794016803d26c6502c02e8051104a000c22f91471c5e0fbc07b8425034a1e7402283c480b301340318e38809b008471b858b002a00c45148599074201bc03480091c660134238866b1c5d008601080591c7100860108063891238ca02cd2e70131008602c83a31836027c01040598132040c03d91e100c60312010c0210746180c20e4021874601646f2802d0132180c7168021011e383c3f38091084a1122010c03f00b2180c0408c1b0206029401040638afe0e8c0c8882922d202640318e0f0122289c71c807d011d018e04c803f0afe0e8c3018191105245a402c8de5010238e413285e91c56029460d8489020638cc010c02113c6018c3f340818102097204cc3a3000601ec04c40a386360b04143933504d501ee2fc824d072a38d403d8e0e813f389c04f8e2f08f206e4001409f89e602042068e2b0bd238d4713857f0006267c4149169116a383a04cc1111bca389c016857f091e11e424582631c7238bc71980810cd638d41d28825105a20bc8a387bf0132124c2518e290b360edc00586e9018a02cc707409988be5074272821f1c55016604c8e39010238d46f28e071c4e016414040999c4e1224719809f0132000a04fc48f1c4d026633d8c1b011a11cc71082cf0189023e6f28e0f011e0246321824d1c69023e0038e27005a306c0408e350d26157457a40598c86383a021c13516a6123c0cc40058156002404780df175e0c1c18086310bae30ec47286f3078215b4185934515a20924487804326b2001402c831f22060dba047c0090f0e03a40768d590029010e10a820703560872004c687046a00ec02186850d0e023c361800902162ffc00740098012010c01d8422811f0024018842280131a143438009011e1cc439a80ab0bc2099c09580010aa626f2047c09110b2023a048c099023e0244055812b011e007400186d51dc9026605580ef06a20742048c51f01320d1c04880bd01320d1c04881fb097602ac3428687011e1cd42658335029204240a385fb1a3e2a2424f40998156147c07784cb01a1024625d86850d0e023c3b2873502d20c1c25c408f8e6a1c6c1ff808f0f0e0e2a047c0ab0b661a1c38d8787075a0ffc2b087350d0a02ac08284d323fa04740fa81eb25ce05ea004cccd0246002404f404d809a003a040c257026d01de004832280eb007c07340338aca00ca037c009071d01b60048c4080d70024696406981be023a02ec009126d016e0048bb680a3002456e404f84e2005201ec26f002900e601280ac806715bc0a7401f803e037c45e801f060a037c00382fb02662b8c111803304a200e42a882a706d2154a01cc01f060a04cc17f88e48067007c182813305fe239400f8305061607e400e82a303fa04cc0438ae3044605e42a8803f025e040c15383690d1a374c040401f84ce013c01c806f03e6014406984c9000e0bec0288015006600e4037801f015602fc4ae823d2232061411b80d3031607cc01e80b7170d014601c80ab010e48ec259813d0f4d00f601c806f01a600540f98007015608ec05f82fb00661434340918f00e6446426b80cc807300cc01e93bd03e6014457182a709ba00e44694051807a4ef410c81f30cfe00cc00a8050807b00f41c88b4680a31a340a2403d807a007c00e8087095e2bfc01f800d05420da41b38269161900f600a8033000e50dc7578144803f01441c88007279a015c121806f277a0cc461c803d0976021c02d80bf003e0864457886f1142143c0a681290e9e3a5c03d8647027d016e019825d00a20e4400a8c39279a01bc02d800d07f21adc094814480b70884028c1f9009f00cc05a403d8066007401e82230442085c00a81f9045a053416e8087006605f41b492e7054e))) (q (ReplayFast.packedGroup 6 0x153c750815b0286270a00bd2db103e20543e7834f0a221b9c1018b8108f6077200ac01507a646d4014401587a646d42f0808f000e000410c83c900ea007c2da8015030645e45178224802b131c4a9400da5ce005c003800d002a037c12b84db0002015c757809c802b00341c8801700220242006c00d002a00ac1764015802e001c0b8806302550036124938b005609341ef824d002a023497381b9005600fc00383c700c216c4211841d004200340e381bd203e1644219809280430f1c095812f027610cc0924017a716005c01f8021001a4492010c673002f008400b8fc90ca23ef2010c02b07fa002a00bc3fd0036002c7e580210032502c00b83fd00160e4426e84d109b600d2010c3fd000e0054016802b0372002c00c802f004215dc0128027104e20a444291692296182a012ce8b005600540168007004a384c1e384051c2a09ec70b4025802a00b42bb8007004a03e47de84051f8100be01583fd00163f2a013cac31152378a010c5b5006e005a008c0110002001c02b84db09ba006c0138037004200f4962808f0cfa1a3404e402180020082013c02f09b61374000800707a6009c21180398a420082013c5d907a600bc26d84d10002037c035805d00ee01b402393330b460e82008c02f09a2006c0008007004e017c1e983cd07fa4d5432588970022144c22f805d0839009e02b8037004d00be000930b003600ea014c0070399008634680d4801f001c0e8400980560082002c2a3012100065da84d12716147c00284230832026c000929103de07ac5da9293250e1e2c02d820d03e2002402f871d285600bc57e82ad013200a2002d3b52526037c0714001800a4ed45da851f250e1e2c949812b00720004007865f0e824bc429b811b0101003e002861f021a041407d800f02ba1a3a01cd3b52526081201ac06f00fe01f4456807a805f4c34098868c80571e9400d803104aa09640158c0f000e246402b864711f900ae00d825504b21b8400381ca80370f6412a800700ae4c240c040178c9201a2009c11f1849003e2c5800f0c7615e2008c4ef283a278c2b78a0c800f00440dc80350026005c003817102c605ac30c80db25ca15944ae80a100560122003c01b0022005c0dc8013000e00d4017800b0c3100be0178010803700449c58013037200d412a816f00361862017d38b0035005e1fe80108027502c008c00700860154008938b002e00e4009804b04ae3ba480c88d506da0b44022802e8073037c01c80968097001c00b80110095004e008938b002e010c2da80128097000c7e786190096036a009c00712c6004c06f802c80970b440518fac802f005c00380112716012c15d8ede8097013412482551cba16242b2800727e600b40088053091e37cc7748ec5088a012c07980c91a31014e0038e1f20323d647f1804b01e6346413f828f0f3e3e2a026c007025a0046021805504da010c02a944300221a32021d38b00ca014ca2187a50b26001c016815100ce0924021804d154e15fc464804b1e9a0a2473b404380ca014c2c9944300ce00d4008800718be010a033c011000e186472c804280cb021c9c580071456019412b80070015019600380031f9e3ef41688fad05622542029c08701be09f400a404d800e022a022c0a31f69010ea998158802300d402186d500be0024366804d232a014c5aa81eb0f4a3a0c008804506cd0136021803500ca181c2c986cd00be1b543d2823504ba00440ed83ad06ee17fc02684a880cb1b34004805f0daa1e94741836300220da40c7804584ba164c033852d1af608ac0ed83768087001c0168035271613842f0801280570a540154035806a0ff401a825904ae001c0be80711f8d00d62b48035010e01c201ac03504aa01ca01ac073000e3864018802d27163fa41248a311ea1006e003803f25ce0222009c60300860214301841d006a010c0098489010601144dc86030c0e006c04683cf088d00d63018043002612240418045000e019400580350c31020e0038e93006a0a247ee404580e2001c748828913723f6a021c013000e180c51588970086020c022848f1be6180c3f38019023610945c740458c06001c44b80431456020c00c800b0129006e0038045003502160038aa7006b00fc0444013800e180c0389011010a004c01f8035112e192c20e83df0946278a042c0071d320a247f18085011326e49eb8522810b001c0284083879e05dc3f34071810612ec003807104b2092c9c5825512323a2c7de8fcb0fd63d2a038c0890b124e2c003808300e24b94042408b9bc60a240624089a716001c25d808324ba020c00380891fe23a3c7f6808b09863d3a045c00704923ef2044c0830906001c25d8031005a02241248a311eb102260038fce810b110c16d408380e212ec97387a527160f9412b800280e301c408884bb2716001c515407180aa11bc2428593000e4e2c348866b1fcd016e3c581c080ab0154055820480ab02ac0958003000e037c016823904aa4e2c6f98edf049228c4762403d9a664b1401e8ae3015628bc268815f010606cc4568084807b02ac10c403b806e00a400e803b00aa092401e819f00e2016c8e3809080ab4eec03c403d837201e4003807100c6154c8e3819b039d00de25d804f007a022401b801501be0e442a4920f0a3e09b41b480548113037c00a8391000e01e40488075011e) (q (ReplayFast.packedGroup 4 0x2e0018b090046003a004c003060a12ba002d43700a1000e00180051f324e2c00280dd000500160028257000600140ba801f0015001600684bb000e000c00f8019024202fc0ea80268007000c12b80110006002403a85e1011e133403940038012000c0478011006201d426680128007002400180112716001412783e4800b027c00281ef15a5004e0568078800700440048073006201d400192e712d602a4047802f0cfe0072008c009004a004c008809e802712ec004802900e900260048257002600ac2b440138012006c00540098026005400b8031001209341fe80030041005e00680168027001c02b801300620602009c00d005a004c3468026802712ec0038057009e136c1c18012805f023c03a84cf01a500b605580e2802f017c00b4021805a3ef47a5857f286900460088020804b0a3c048401380260062001c025000500760008218800b00740024029823e0062013d38b12c5009603981550011008e1838151023e035a010c007037d0066039800d0005005e02c801584ae0f4c00b84af0082007c2f080150792161c00380190126461c01983f30f7a01ca00bc5e1002a0f242c38017000e024c8c3802307520afc11840178746061a00ac3d3236a000401883c9000e005401681df039a28bc05f823b002e0674a6585130f22) (ReplayFast.packedGroup 2 0x1400192c7000a000c45880050002002400380388013001435f800280030004002c003000e002c61c81cb003e4ab4182878d03be19fc00281a700110016001800700164ab43c681df1872072c33f801f001a0012005c003000e003c0e9800b0396133c11882f90051)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37811 : (runProg 6 (evenMask 217) (s37811,get4 s37811 0) p37811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h28 h42 h82 h84 h86 h88 h90 h100 h102 h104 h106
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R (R Z7549 u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z5048,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1917,Z6139,Z1917,Z1917⟩,⟨(R u113 Z2745 113),(R Z6765 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3773,Z7694,(R u84 Z184 84)⟩,⟨Z1086,(R Z5352 u86 86),Z1086,Z1086⟩,⟨(R u42 Z2149 42),(R (R Z6354 u28 28) u88 88),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R Z6934 u28 28),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4637,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1429 84),Z5703,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2351,Z6504,Z2351,Z2351⟩,⟨Z3177,(R Z7115 u28 28),Z3177,Z3177⟩⟩,⟨⟨Z617,(R Z4856 u8 8),Z617,Z617⟩,⟨Z1630,Z6011,Z1630,Z1630⟩,⟨(R u49 Z2549 49),(R Z6631 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3272 63),(R Z7400 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3619,(R Z7573 u28 28),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z790 79),(R Z5086 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1975 102),Z6166,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2801 u86 86),(R Z6806 u28 28),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7731,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R Z5396 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2214,(R Z6390 u88 88),Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R (R Z6975 u28 28) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z4750 u8 8),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1482,Z5828,Z1482,Z1482⟩,⟨(R u102 Z2389 102),(R Z6544 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3212,Z7136,Z3212,Z3212⟩⟩,⟨⟨Z688,(R Z4896 u8 8),Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6038,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6659,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3319,Z7441,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7642 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z5144,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2029,Z6284,Z2029,Z2029⟩,⟨Z2871,Z6834,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z288 102),Z3881,Z7765,(R u102 Z288 102)⟩,⟨Z1280,Z5442,Z1280,Z1280⟩,⟨(R u42 Z2246 42),Z6428,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3099,Z7034,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4791 u8 8) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1508,Z5860,Z1508,Z1508⟩,⟨Z2476,Z6568,Z2476,Z2476⟩,⟨Z3228,Z7170,Z3228,Z3228⟩⟩,⟨⟨Z713,Z4920,Z713,Z713⟩,⟨(R u100 Z1800 100),Z6071,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6690,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3432,(R (R Z7504 u28 28) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R Z7676 u28 28),(R u65 Z130 65)⟩,⟨Z1025,(R Z5314 u86 86),Z1025,Z1025⟩,⟨(R Z2131 u106 106),Z6318,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2920 49),Z6882,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,(R Z4039 u8 8),Z7840,Z349⟩,⟨(R Z1363 u28 28),Z5508,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2288 100),(R Z6458 u28 28),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3121,(R (R Z7088 u88 88) u104 104),Z3121,Z3121⟩⟩,⟨⟨Z594,(R Z4812 u8 8),Z594,Z594⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5974 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6600,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),Z7343,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4998,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z1868 100),Z6106,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6716,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3517,(R Z7520 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R Z7556 u88 88),(R u1 Z7 1)⟩,⟨Z758,Z5053,Z758,Z758⟩,⟨(R u102 Z1957 102),Z6147,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2775,Z6782,Z2775,Z2775⟩⟩,⟨⟨Z194,Z3799,Z7709,Z194⟩,⟨Z1096,(R Z5361 u86 86),Z1096,Z1096⟩,⟨(R u42 Z2153 42),(R Z6362 u88 88),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3012 u106 106),Z6944,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4733 u8 8),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1439,Z5738,Z1439,Z1439⟩,⟨Z2358,Z6520,Z2358,Z2358⟩,⟨Z3196,Z7120,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R Z4878 u8 8),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1653 u88 88),Z6016,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6639 u104 104),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3292 127),(R Z7409 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7581 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z794 79),Z5091,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1998,(R Z6240 u88 88),Z1998,Z1998⟩,⟨(R u63 Z2821 63),(R Z6820 u28 28),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z247,Z3861,(R Z7751 u104 104),Z247⟩,⟨Z1186,(R Z5408 u86 86),Z1186,Z1186⟩,⟨Z2223,(R Z6395 u88 88),Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R Z6980 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4756 u8 8),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1495,Z5833,Z1495,Z1495⟩,⟨Z2401,Z6551,Z2401,Z2401⟩,⟨Z3216,(R Z7155 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z693,(R Z4900 u8 8),Z693,Z693⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6046 u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R Z7472 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,(R Z7648 u28 28),(R u1 Z90 1)⟩,⟨(R u84 (R u82 Z998 82) 84),Z5166,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u38 38),Z6291,(R (R (R Z2053 u8 8) u36 36) u38 38),(R (R (R Z2053 u8 8) u36 36) u38 38)⟩,⟨Z2878,Z6838,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z315 15),Z3886,Z7796,(R u15 Z315 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5456,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u42 Z2254 42),Z6439,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3107,Z7057,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4796 u8 8) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1513 26),Z5867,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2492,Z6579,Z2492,Z2492⟩,⟨(R u63 Z3235 63),Z7305,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,(R Z4941 u86 86),Z717,Z717⟩,⟨(R u100 Z1847 100),Z6080,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2681 100),Z6696,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3451,(R (R Z7508 u28 28) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3739,(R Z7680 u28 28),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1063,(R Z5323 u86 86),Z1063,Z1063⟩,⟨(R u42 Z2137 42),Z6331,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2943 113),(R Z6889 u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4044 u8 8),Z7847,(R Z401 u104 104)⟩,⟨Z1371,Z5647,Z1371,Z1371⟩,⟨Z2303,(R Z6476 u28 28),Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R Z7092 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z603,(R Z4834 u8 8),Z603,Z603⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5984 u28 28),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),Z6611,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),Z7350,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5010,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,Z6120,Z1886,Z1886⟩,⟨(R u49 Z2706 49),Z6721,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3531,(R Z7526 u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7560 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z5075 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1967 102),Z6155,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2779 u38 38),(R Z6795 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,Z7718,(R u1 Z201 1)⟩,⟨Z1130,(R Z5368 u86 86),Z1130,Z1130⟩,⟨(R u42 Z2159 42),(R Z6370 u88 88),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6954 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z459,(R Z4739 u8 8),Z459,Z459⟩,⟨Z1452,Z5748,Z1452,Z1452⟩,⟨(R u42 Z2367 42),Z6528,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3200,Z7126,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4882 u8 8),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),Z6022,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2575 113),(R Z6644 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3296 127),(R Z7424 u28 28),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7631,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5101,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z6249,Z2015,Z2015⟩,⟨(R u127 Z2841 127),(R Z6824 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3868,Z7755,(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5413 u86 86),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2236,(R Z6400 u88 88),Z2236,Z2236⟩,⟨Z3071,Z6989,Z3071,Z3071⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4764 u8 8),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1500,Z5837,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6558,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,Z7159,Z3220,Z3220⟩⟩,⟨⟨Z702,(R Z4905 u86 86),Z702,Z702⟩,⟨(R Z1786 u36 36),Z6060,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),Z6672,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3353,(R Z7491 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R Z7659 u28 28),(R u65 Z115 65)⟩,⟨(R u84 Z1005 84),Z5170,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u42 Z2089 42),Z6298,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z2906 u104 104),Z6847,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3988 u8 8) u86 86),(R Z7826 u104 104),(R u79 Z331 79)⟩,⟨(R u26 Z1298 26),Z5462,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u100 Z2273 100),Z6447,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3111,Z7067,Z3111,Z3111⟩⟩,⟨⟨Z565,(R Z4801 u8 8),Z565,Z565⟩,⟨(R u26 Z1517 26),Z5882,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2503,Z6587,Z2503,Z2503⟩,⟨(R u63 Z3247 63),(R Z7315 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z721,(R Z4948 u86 86),Z721,Z721⟩,⟨(R u100 Z1854 100),Z6090,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2685 100),Z6703,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3458,(R Z7512 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3760,(R Z7684 u28 28),(R u84 Z173 84)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5341 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u42 Z2141 42),Z6338,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2953 113),Z6899,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4272 u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1389,Z5658,Z1389,Z1389⟩,⟨Z2327,(R Z6484 u28 28),Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z7107 u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z607,(R Z4838 u8 8),Z607,Z607⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5992,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z6618,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,Z7356,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),Z5032,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),(R Z6124 u28 28),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2727 113),Z6730,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3546,(R Z7530 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7565 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z5082 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6160,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2790,(R Z6801 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),Z3829,Z7726,(R u65 Z226 65)⟩,⟨Z1171,(R Z5372 u86 86),Z1171,Z1171⟩,⟨Z2204,(R Z6378 u88 88),Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R Z6958 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4746 u8 8),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1471,Z5824,Z1471,Z1471⟩,⟨(R u102 Z2382 102),Z6536,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3208,Z7132,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),(R Z4892 u8 8),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6028,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6651 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3300 127),(R Z7432 u28 28),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R Z7638 u28 28),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z5134,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2024 u104 104),Z6272,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6828 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3876,Z7759,(R u102 Z277 102)⟩,⟨(R u26 Z1236 26),(R Z5417 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨(R Z3094 u28 28),Z6998,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4784 u8 8) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1504,Z5856,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6563,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,Z7165,Z3224,Z3224⟩⟩,⟨⟨Z708,Z4916,Z708,Z708⟩,⟨(R u100 Z1796 100),Z6066,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2658,Z6680,Z2658,Z2658⟩,⟨Z3373,(R Z7500 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R (R Z7671 u28 28) u104 104),(R u65 Z126 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z5186,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2122,Z6310,Z2122,Z2122⟩,⟨(R (R Z2910 u88 88) u104 104),Z6870,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4008 u8 8),Z7835,(R u79 Z341 79)⟩,⟨(R (R u26 Z1311 26) u28 28),Z5503,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2278,(R Z6451 u28 28),Z2278,Z2278⟩,⟨Z3116,Z7081,Z3116,Z3116⟩⟩,⟨⟨(R Z589 u28 28),(R Z4808 u8 8),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1529,Z5955,Z1529,Z1529⟩,⟨(R u49 Z2510 49),Z6594,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z7319 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4955,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1864 100),Z6095,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6710,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3500,(R Z7516 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3764,(R Z7690 u104 104),(R u84 Z179 84)⟩,⟨Z1079,(R Z5348 u86 86),Z1079,Z1079⟩,⟨(R u42 Z2145 42),Z6346,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2961,Z6921,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),(R Z4312 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1425 84),Z5662,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2345,(R Z6491 u28 28),Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R (R Z7111 u28 28) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z613,(R Z4851 u8 8),Z613,Z613⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5999,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),Z6623,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),Z7387,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5043,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1901 102),Z6131,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2738 113),Z6738,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3563,(R Z7545 u88 88),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R (R Z7551 u88 88) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z5050,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z6140,Z1923,Z1923⟩,⟨Z2753,Z6768,Z2753,Z2753⟩⟩,⟨⟨(R u100 Z185 100),Z3793,Z7695,(R u100 Z185 100)⟩,⟨Z1090,(R Z5358 u86 86),Z1090,Z1090⟩,⟨(R u42 Z2150 42),(R (R Z6356 u28 28) u88 88),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6935,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4680,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1430,Z5704,Z1430,Z1430⟩,⟨Z2352,(R Z6507 u104 104),Z2352,Z2352⟩,⟨Z3185,(R Z7116 u28 28),Z3185,Z3185⟩⟩,⟨⟨Z618,(R Z4857 u8 8),Z618,Z618⟩,⟨(R Z1631 u28 28),Z6012,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2568 113),(R Z6632 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3273 63),(R Z7401 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7575 u28 28),Z35⟩,⟨(R u79 Z791 79),(R Z5087 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6167,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2806,Z6817,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3858,Z7732,(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R Z5404 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2217,(R Z6391 u88 88),Z2217,Z2217⟩,⟨(R u127 Z3051 127),(R Z6977 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z486,(R (R Z4752 u8 8) u86 86),Z486,Z486⟩,⟨Z1491,Z5830,Z1491,Z1491⟩,⟨Z2390,Z6546,Z2390,Z2390⟩,⟨Z3213,Z7151,Z3213,Z3213⟩⟩,⟨⟨Z689,(R Z4897 u8 8),Z689,Z689⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6660,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,(R Z7446 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3683,(R (R Z7645 u28 28) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 Z951 84),Z5145,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2038,Z6286,Z2038,Z2038⟩,⟨Z2872,Z6835,Z2872,Z2872⟩⟩,⟨⟨(R u102 Z291 102),Z3882,Z7766,(R u102 Z291 102)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5450,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2248,Z6432,Z2248,Z2248⟩,⟨Z3100,Z7035,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4793 u8 8) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1510,Z5863,Z1510,Z1510⟩,⟨Z2477,Z6570,Z2477,Z2477⟩,⟨Z3229,Z7171,Z3229,Z3229⟩⟩,⟨⟨Z714,(R Z4937 u86 86),Z714,Z714⟩,⟨Z1809,(R Z6074 u104 104),Z1809,Z1809⟩,⟨(R (R Z2673 u20 20) u36 36),Z6691,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3433,(R (R (R Z7505 u28 28) u88 88) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3724,(R Z7677 u28 28),Z139⟩,⟨Z1044,(R Z5315 u86 86),Z1044,Z1044⟩,⟨(R Z2133 u106 106),(R Z6322 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2921 49),Z6883,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z380,(R Z4040 u8 8),Z7841,Z380⟩,⟨(R Z1364 u28 28),Z5604,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2291 u106 106),(R Z6460 u28 28),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3122,(R Z7089 u88 88),Z3122,Z3122⟩⟩,⟨⟨Z595,(R Z4827 u8 8),Z595,Z595⟩,⟨(R (R Z1548 u86 86) u90 90),Z5978,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),(R Z6603 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z7344,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5006,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u100 Z1869 100) u104 104),Z6108,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2700,(R Z6717 u88 88),Z2700,Z2700⟩,⟨Z3524,(R Z7521 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R Z7557 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z5054,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1958 102),Z6148,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2776 u38 38),Z6791,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R Z7715 u104 104),(R u1 Z195 1)⟩,⟨Z1100,(R Z5362 u86 86),Z1100,Z1100⟩,⟨(R u42 Z2154 42),(R Z6363 u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3013 u90 90),(R (R Z6947 u28 28) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4735 u8 8) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1440 84),Z5739,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u42 Z2360 42),Z6522,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3197,(R Z7121 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4879 u8 8),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1654 u88 88),Z6018,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2572 113),(R Z6640 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3293 127),(R Z7410 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7596,(R u1 Z40 1)⟩,⟨Z810,Z5098,Z810,Z810⟩,⟨Z2001,Z6242,Z2001,Z2001⟩,⟨(R u127 Z2834 127),(R Z6821 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z268 u8 8),Z3863,(R Z7752 u104 104),(R Z268 u8 8)⟩,⟨Z1191,(R Z5409 u86 86),Z1191,Z1191⟩,⟨Z2224,(R Z6396 u88 88),Z2224,Z2224⟩,⟨(R u127 Z3062 127),(R Z6981 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4757 u8 8),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1496,Z5834,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6552,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3217,(R Z7156 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z694,(R Z4901 u8 8),Z694,Z694⟩,⟨Z1765,(R Z6048 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6668,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,Z7486,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R Z7650 u28 28),(R u1 Z91 1)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5167,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u38 38),Z6292,(R (R (R Z2056 u8 8) u36 36) u38 38),(R (R (R Z2056 u8 8) u36 36) u38 38)⟩,⟨Z2880,Z6842,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z318 15),(R Z3976 u8 8),(R Z7819 u104 104),(R u15 Z318 15)⟩,⟨(R Z1287 u81 81),Z5458,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2255 42),Z6440,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3108,Z7058,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4797 u8 8) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1514,Z5869,Z1514,Z1514⟩,⟨Z2493,Z6580,Z2493,Z2493⟩,⟨(R u63 Z3237 63),(R (R Z7308 u28 28) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,(R Z4944 u86 86),Z718,Z718⟩,⟨(R u100 Z1848 100),Z6083,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u84 Z2682 84),Z6699,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3452,(R (R Z7509 u28 28) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3756,(R Z7681 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨Z1064,(R Z5325 u86 86),Z1064,Z1064⟩,⟨(R u42 Z2138 42),Z6334,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2946 113),Z6890,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4060 u86 86),Z7848,(R (R Z402 u88 88) u104 104)⟩,⟨Z1375,Z5648,Z1375,Z1375⟩,⟨Z2317,(R Z6478 u28 28),Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R Z7093 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z604,(R Z4835 u8 8),Z604,Z604⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5986,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6612,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z7351,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5011,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R Z6121 u28 28),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6724 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R Z7527 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R Z7562 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z5076 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1968 102),Z6156,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2781,(R Z6796 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z213 1),Z3816,Z7719,(R u1 Z213 1)⟩,⟨Z1153,(R Z5369 u86 86),Z1153,Z1153⟩,⟨Z2189,(R Z6372 u88 88),Z2189,Z2189⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6955 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4740 u8 8),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1468,Z5749,Z1468,Z1468⟩,⟨(R u102 Z2376 102),Z6532,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3201,Z7127,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R Z4889 u8 8),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6024,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6646 u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3297 127),(R (R Z7427 u28 28) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,Z7632,(R u65 Z63 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5124,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2016,Z6250,Z2016,Z2016⟩,⟨(R u127 Z2846 127),(R Z6825 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3873,Z7756,(R Z272 u38 38)⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5414 u86 86),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2237,(R Z6402 u28 28),Z2237,Z2237⟩,⟨Z3085,Z6990,Z3085,Z3085⟩⟩,⟨⟨Z512,(R Z4765 u8 8),Z512,Z512⟩,⟨(R u26 Z1501 26),Z5853,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6559,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,Z7161,Z3221,Z3221⟩⟩,⟨⟨Z703,Z4910,Z703,Z703⟩,⟨(R Z1787 u36 36),Z6062,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,Z6675,Z2645,Z2645⟩,⟨Z3357,(R (R Z7494 u88 88) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R Z7662 u28 28),(R u65 Z116 65)⟩,⟨(R u84 Z1006 84),Z5178,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2102,(R Z6304 u28 28),Z2102,Z2102⟩,⟨(R Z2907 u88 88),(R Z6866 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4000 u8 8),(R Z7831 u104 104),(R u79 Z334 79)⟩,⟨(R u26 Z1307 26),Z5463,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2274,Z6448,Z2274,Z2274⟩,⟨Z3112,(R Z7068 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z567,(R Z4802 u8 8),Z567,Z567⟩,⟨(R u26 Z1518 26),Z5883,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2504 u104 104),Z6588,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),(R Z7316 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z722,(R Z4949 u86 86),Z722,Z722⟩,⟨(R u100 Z1858 100),Z6091,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u84 Z2686 84),Z6704,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3460,(R Z7513 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3761,(R Z7685 u28 28),(R u100 Z174 100)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5344 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u42 Z2142 42),Z6340,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2955 113),Z6900,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,(R Z4284 u86 86),Z406,Z406⟩,⟨Z1390,Z5659,Z1390,Z1390⟩,⟨Z2342,(R Z6486 u28 28),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z7108 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z610,(R Z4845 u8 8),Z610,Z610⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5994,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6619,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3265 63),Z7361,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5033,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z6127,Z1897,Z1897⟩,⟨(R u113 Z2731 113),(R Z6734 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3547,(R Z7535 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7566 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z787 79),(R Z5083 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6161,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2791 102),(R Z6803 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7727,(R u65 Z227 65)⟩,⟨Z1174,(R Z5391 u86 86),Z1174,Z1174⟩,⟨Z2210,(R Z6380 u88 88),Z2210,Z2210⟩,⟨(R u63 Z3037 63),(R Z6959 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4747 u8 8),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1478,Z5825,Z1478,Z1478⟩,⟨(R u102 Z2383 102),Z6539,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3209,Z7133,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),(R Z4893 u8 8),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6030,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6652 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3316,(R Z7433 u28 28),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3663,(R Z7639 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z941 u20 20),Z5135,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2025 u104 104),Z6276,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),Z6829,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3878,Z7761,(R u102 Z282 102)⟩,⟨Z1273,Z5438,Z1273,Z1273⟩,⟨Z2242,Z6410,Z2242,Z2242⟩,⟨(R Z3095 u28 28),Z6999,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4786 u8 8) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1505 26),Z5857,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2454,Z6564,Z2454,Z2454⟩,⟨Z3225,Z7166,Z3225,Z3225⟩⟩,⟨⟨Z709,Z4917,Z709,Z709⟩,⟨(R u100 Z1797 100),Z6067,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2668 u36 36),Z6683,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3375,(R (R Z7501 u28 28) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R (R Z7672 u28 28) u104 104),(R u65 Z127 65)⟩,⟨(R u84 Z1016 84),Z5187,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2125,Z6311,Z2125,Z2125⟩,⟨(R (R Z2911 u88 88) u104 104),Z6873,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4020 u8 8),Z7836,(R u79 Z343 79)⟩,⟨(R (R u26 (R Z1312 u18 18) 26) u28 28),Z5504,(R (R u26 (R Z1312 u18 18) 26) u28 28),(R (R u26 (R Z1312 u18 18) 26) u28 28)⟩,⟨(R u100 Z2285 100),(R Z6452 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3118,(R (R Z7083 u28 28) u88 88),Z3118,Z3118⟩⟩,⟨⟨(R Z590 u28 28),(R Z4809 u8 8),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1530,Z5958,Z1530,Z1530⟩,⟨(R u49 Z2512 49),Z6595,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3252 127),(R Z7332 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4960,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6096,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u100 Z2690 100),Z6711,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3501,(R Z7517 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3765,Z7691,(R u84 Z181 84)⟩,⟨Z1080,(R Z5349 u86 86),Z1080,Z1080⟩,⟨(R u42 Z2146 42),Z6347,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2965,Z6930,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4328,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1426,Z5693,Z1426,Z1426⟩,⟨Z2347,(R Z6492 u28 28),Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z7112 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z614,(R Z4853 u8 8),Z614,Z614⟩,⟨Z1606,(R Z6002 u104 104),Z1606,Z1606⟩,⟨(R u49 Z2544 49),Z6624,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z7395,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5044,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1905 102),Z6132,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2739 113),Z6742,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3564,(R (R Z7546 u88 88) u104 104),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R Z7552 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z5051,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1955 102),(R Z6143 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2768,Z6778,Z2768,Z2768⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3794,Z7696,(R u100 (R u84 Z186 84) 100)⟩,⟨Z1091,(R Z5359 u86 86),Z1091,Z1091⟩,⟨(R u42 Z2151 42),(R Z6358 u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2992,Z6936,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4712,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1437 84),Z5726,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u42 Z2354 42),Z6512,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3194,(R Z7117 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R Z4858 u8 8),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1644,Z6014,Z1644,Z1644⟩,⟨(R u113 Z2569 113),(R Z6635 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3274 63),(R Z7407 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7576 u28 28),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z5089,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z6168,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6818 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R Z7749 u104 104),(R u65 Z239 65)⟩,⟨Z1181,(R Z5405 u86 86),Z1181,Z1181⟩,⟨Z2218,(R Z6392 u88 88),Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R Z6978 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z496,(R Z4753 u8 8),Z496,Z496⟩,⟨Z1492,Z5831,Z1492,Z1492⟩,⟨(R u102 Z2394 102),Z6547,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R Z7153 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z690,(R Z4898 u8 8),Z690,Z690⟩,⟨(R (R Z1735 u36 36) u38 38),Z6042,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2623 113),Z6663,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,Z7451,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7646 u28 28),Z88⟩,⟨(R u84 Z952 84),Z5146,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6288,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2874,Z6836,Z2874,Z2874⟩⟩,⟨⟨(R Z294 u86 86),Z3883,Z7767,(R Z294 u86 86)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5452,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2249,Z6436,Z2249,Z2249⟩,⟨Z3101,(R Z7054 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4794 u8 8) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1511 26),Z5864,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2478,Z6571,Z2478,Z2478⟩,⟨(R u63 Z3232 63),Z7172,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,(R Z4939 u86 86),Z715,Z715⟩,⟨Z1817,(R Z6075 u104 104),Z1817,Z1817⟩,⟨Z2678,Z6692,Z2678,Z2678⟩,⟨Z3434,(R (R Z7506 u28 28) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7678 u28 28),Z141⟩,⟨Z1046,(R Z5316 u86 86),Z1046,Z1046⟩,⟨(R Z2134 u106 106),(R Z6323 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),Z6885,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,(R Z4041 u8 8),Z7845,Z390⟩,⟨(R Z1366 u28 28),Z5639,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,(R Z6472 u28 28),Z2295,Z2295⟩,⟨Z3123,(R Z7090 u88 88),Z3123,Z3123⟩⟩,⟨⟨Z601,(R Z4830 u8 8),Z601,Z601⟩,⟨(R Z1550 u86 86),Z5980,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2526 113),Z6607,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R Z7346 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z5008,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6112,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u49 Z2701 49),(R Z6719 u28 28),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3527,(R (R Z7524 u88 88) u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7558 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z5055,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1959 102),Z6151,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2777 u38 38),(R Z6793 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3810,(R Z7716 u104 104),(R u1 Z199 1)⟩,⟨(R Z1101 u18 18),(R Z5365 u86 86),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u42 Z2155 42),(R Z6364 u88 88),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6948 u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4736 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1443 u90 90),Z5740,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u42 Z2361 42),Z6524,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3198,Z7124,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R Z4880 u8 8),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1655,Z6019,Z1655,Z1655⟩,⟨(R u113 Z2573 113),(R Z6642 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3294 127),Z7412,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7617 u104 104),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5099,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2002,(R Z6246 u28 28),Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R (R Z6822 u28 28) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3864,(R Z7753 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨Z1197,(R Z5411 u86 86),Z1197,Z1197⟩,⟨Z2229,(R Z6398 u88 88),Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6982,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4760 u8 8),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1497,Z5835,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3218,(R Z7157 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z695,(R Z4902 u8 8),Z695,Z695⟩,⟨Z1782,(R Z6054 u28 28),Z1782,Z1782⟩,⟨(R u113 Z2634 113),Z6670,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3351,(R (R Z7489 u28 28) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R Z7651 u28 28),(R u1 Z92 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z5168,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2083,(R Z6294 u88 88),Z2083,Z2083⟩,⟨Z2881,Z6844,Z2881,Z2881⟩⟩,⟨⟨(R u15 Z320 15),(R Z3980 u8 8),(R Z7824 u104 104),(R u15 Z320 15)⟩,⟨(R u26 Z1294 26),Z5459,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u42 Z2258 42),Z6443,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3109,Z7062,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4798 u8 8) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1515,Z5870,Z1515,Z1515⟩,⟨(R Z2501 u104 104),Z6583,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3239 63),(R Z7309 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,(R Z4946 u86 86),Z719,Z719⟩,⟨(R u100 Z1852 100),Z6087,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6700,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3454,(R (R Z7510 u28 28) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3758,(R Z7682 u28 28),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5326 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u42 Z2139 42),Z6335,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2947 113),Z6891,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4128 u86 86),Z7850,(R (R Z403 u88 88) u104 104)⟩,⟨Z1381,Z5650,Z1381,Z1381⟩,⟨Z2318,(R Z6480 u28 28),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z7094 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z605,(R Z4836 u8 8),Z605,Z605⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5988,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6615,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z7352,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5030,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),(R Z6122 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2717 49),Z6728,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3538,(R Z7528 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7563 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R Z5077 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1969 102),Z6158,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2782 102),(R Z6797 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,Z7720,(R u65 Z221 65)⟩,⟨Z1167,(R Z5370 u86 86),Z1167,Z1167⟩,⟨Z2191,(R (R Z6374 u88 88) u104 104),Z2191,Z2191⟩,⟨Z3018,(R Z6956 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u42 Z463 42),(R Z4743 u8 8),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1469,Z5751,Z1469,Z1469⟩,⟨Z2377,Z6534,Z2377,Z2377⟩,⟨Z3202,(R Z7130 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z657 79),(R Z4890 u8 8),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6026,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6647 u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3298 127),(R Z7429 u28 28),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3649,(R Z7633 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5126,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2019,Z6256,Z2019,Z2019⟩,⟨(R u127 Z2847 127),(R Z6826 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3874,Z7757,(R (R Z273 u8 8) u38 38)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5415 u86 86),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2238,(R Z6404 u28 28),Z2238,Z2238⟩,⟨Z3092,Z6991,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z518 15),(R Z4766 u8 8),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1502,Z5854,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6560,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3222,Z7162,Z3222,Z3222⟩⟩,⟨⟨Z704,Z4913,Z704,Z704⟩,⟨(R Z1788 u36 36),Z6063,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z6676,Z2647,Z2647⟩,⟨Z3359,(R Z7498 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R (R Z7668 u28 28) u104 104),(R u65 Z117 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5179,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2109,Z6306,Z2109,Z2109⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6867 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4005 u8 8),(R Z7832 u104 104),(R u79 Z335 79)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),Z5484,(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,⟨(R u100 Z2276 100),(R Z6449 u28 28),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3113,(R Z7070 u28 28),Z3113,Z3113⟩⟩,⟨⟨Z580,(R Z4805 u8 8),Z580,Z580⟩,⟨(R u26 Z1519 26),Z5911,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2505 u104 104),Z6590,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3249 127),(R Z7317 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z723,(R Z4950 u86 86),Z723,Z723⟩,⟨(R u100 Z1859 100),Z6092,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2687 100),Z6707,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3465,(R Z7514 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3762,(R Z7686 u28 28),(R u84 Z175 84)⟩,⟨(R Z1075 u81 81),(R Z5346 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2143 42),Z6342,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2956 113),Z6917,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4300 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,Z5660,Z1392,Z1392⟩,⟨Z2343,(R Z6488 u28 28),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z7109 u28 28),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z611,(R Z4846 u8 8),Z611,Z611⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5995,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6620,Z2541,Z2541⟩,⟨(R u63 Z3266 63),(R Z7381 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5035,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1899 102),Z6128,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2732 113),(R Z6736 u28 28),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3550,(R Z7538 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,(R Z7567 u28 28),(R u65 Z30 65)⟩,⟨(R u79 Z788 79),(R Z5084 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6163,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2793 102),(R Z6804 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,Z7729,(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R Z5393 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2211,(R Z6386 u88 88),Z2211,Z2211⟩,⟨(R u127 Z3045 127),(R Z6971 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4748 u8 8),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1480,Z5826,Z1480,Z1480⟩,⟨Z2384,Z6540,Z2384,Z2384⟩,⟨Z3210,Z7134,Z3210,Z3210⟩⟩,⟨⟨Z671,(R Z4894 u8 8),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6031,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6655,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,Z7434,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R Z7640 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z5136,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2027 u104 104),Z6280,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,(R Z6832 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z284,Z3879,Z7762,Z284⟩,⟨Z1274,Z5439,Z1274,Z1274⟩,⟨(R u42 Z2243 42),Z6412,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3096 u28 28),Z7000,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4787 u8 8) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1506 26),Z5858,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2465,Z6566,Z2465,Z2465⟩,⟨Z3226,Z7167,Z3226,Z3226⟩⟩,⟨⟨Z710,Z4918,Z710,Z710⟩,⟨(R u100 Z1798 100),Z6068,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6687,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3378,(R (R Z7502 u28 28) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7673 u28 28),(R u65 Z128 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5189,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2128,Z6312,Z2128,Z2128⟩,⟨Z2912,Z6880,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),(R Z4036 u8 8),Z7837,(R u79 Z344 79)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),Z5505,(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,⟨(R u100 Z2286 100),(R Z6454 u28 28),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3119,(R Z7084 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R Z591 u28 28),(R Z4810 u8 8),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1536,Z5960,Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6596,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R Z7338 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4963,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6099,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u84 Z2691 84),Z6712,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3505,(R Z7518 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3767,Z7692,(R u100 Z182 100)⟩,⟨Z1084,(R Z5350 u86 86),Z1084,Z1084⟩,⟨(R u42 Z2147 42),Z6348,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u42 Z2977 42),Z6931,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z434 65),Z4540,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,Z5694,Z1427,Z1427⟩,⟨Z2348,Z6494,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z7113 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z615,(R Z4854 u8 8),Z615,Z615⟩,⟨(R Z1628 u28 28),(R Z6003 u104 104),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2546 49),Z6627,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z7397,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),Z5045,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1906 102),Z6135,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2743 113),Z6746,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,(R (R Z7547 u88 88) u104 104),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R Z7553 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z5052,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1956 102),(R Z6144 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2774 u38 38),(R Z6781 u28 28),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3795,Z7702,(R u100 (R u84 Z187 84) 100)⟩,⟨Z1092,(R Z5360 u86 86),Z1092,Z1092⟩,⟨(R u42 Z2152 42),(R Z6360 u88 88),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3002,Z6943,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z4716,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1438 84),Z5727,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u42 Z2355 42),Z6516,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3195,Z7118,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R Z4877 u8 8),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1645,Z6015,Z1645,Z1645⟩,⟨(R u113 Z2570 113),(R Z6636 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3291 127),(R Z7408 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7577 u28 28),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),Z5090,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1978,(R Z6238 u88 88),Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R Z6819 u28 28),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3860,(R Z7750 u104 104),Z244⟩,⟨Z1184,(R Z5406 u86 86),Z1184,Z1184⟩,⟨Z2219,(R Z6394 u88 88),Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R Z6979 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4755 u8 8),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1494,Z5832,Z1494,Z1494⟩,⟨(R Z2397 u106 106),Z6548,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3215,(R Z7154 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z692,(R Z4899 u8 8),Z692,Z692⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6044,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2624 113),Z6664,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3322,Z7452,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R Z7647 u28 28),(R u1 Z89 1)⟩,⟨(R Z969 u81 81),Z5147,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u38 38),Z6290,(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R (R Z2052 u8 8) u36 36) u38 38)⟩,⟨Z2875,Z6837,Z2875,Z2875⟩⟩,⟨⟨Z300,Z3885,Z7768,Z300⟩,⟨(R (R Z1285 u81 81) u90 90),Z5453,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2252,Z6438,Z2252,Z2252⟩,⟨Z3105,(R Z7056 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4795 u8 8) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1512 26),Z5865,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2479,(R Z6575 u104 104),Z2479,Z2479⟩,⟨(R u63 Z3233 63),Z7296,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,(R Z4940 u86 86),Z716,Z716⟩,⟨(R u100 Z1846 100),Z6079,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u84 Z2680 84),Z6695,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3437,(R (R Z7507 u28 28) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3735,(R Z7679 u28 28),(R (R Z163 u8 8) u36 36)⟩,⟨Z1048,(R Z5321 u86 86),Z1048,Z1048⟩,⟨Z2135,Z6328,Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z6887 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4043 u8 8),Z7846,(R Z400 u88 88)⟩,⟨Z1370,Z5640,Z1370,Z1370⟩,⟨Z2300,(R Z6474 u28 28),Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z7091 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z602,(R Z4832 u8 8),Z602,Z602⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5982 u28 28),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z7348,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z737 15),Z5009,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R Z6116 u88 88),Z1871,Z1871⟩,⟨(R u49 Z2705 49),Z6720,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3528,(R Z7525 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7559 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z5073 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1960 102),Z6152,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2778 u38 38),(R (R Z6794 u28 28) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R Z7717 u104 104),(R u1 Z200 1)⟩,⟨Z1129,(R Z5367 u86 86),Z1129,Z1129⟩,⟨(R u42 Z2156 42),(R Z6366 u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6949 u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z455,(R Z4738 u8 8),Z455,Z455⟩,⟨Z1447,Z5747,Z1447,Z1447⟩,⟨Z2364,Z6527,Z2364,Z2364⟩,⟨Z3199,Z7125,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R Z4881 u8 8),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1656 u88 88),Z6020,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6643 u104 104),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3295 127),(R Z7423 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7630,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5100,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2003,(R Z6248 u28 28),Z2003,Z2003⟩,⟨(R u127 Z2840 127),(R Z6823 u28 28),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3866,Z7754,(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5412 u86 86),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2230,(R Z6399 u88 88),Z2230,Z2230⟩,⟨Z3068,(R Z6985 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4763 u8 8),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1499,Z5836,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6556,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3219,Z7158,Z3219,Z3219⟩⟩,⟨⟨Z697,(R Z4903 u8 8),Z697,Z697⟩,⟨Z1783,(R Z6056 u28 28),Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6671,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,(R Z7490 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,(R Z7655 u28 28),(R u1 Z104 1)⟩,⟨(R u84 Z1004 84),Z5169,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u42 Z2084 42),(R Z6296 u88 88),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2883,Z6846,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z3987 u8 8) u86 86),(R Z7825 u104 104),(R u79 Z328 79)⟩,⟨(R u26 Z1295 26),Z5460,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2261,Z6446,Z2261,Z2261⟩,⟨Z3110,Z7066,Z3110,Z3110⟩⟩,⟨⟨Z562,(R Z4800 u8 8),Z562,Z562⟩,⟨Z1516,Z5871,Z1516,Z1516⟩,⟨(R Z2502 u104 104),Z6584,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3242 63),(R Z7310 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z720,(R Z4947 u86 86),Z720,Z720⟩,⟨(R u100 Z1853 100),Z6088,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2684,Z6702,Z2684,Z2684⟩,⟨Z3456,(R (R Z7511 u28 28) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3759,(R Z7683 u28 28),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5340 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u42 Z2140 42),Z6336,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2952 113),Z6898,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4264 u86 86),Z7852,(R (R Z404 u88 88) u104 104)⟩,⟨Z1388,Z5651,Z1388,Z1388⟩,⟨Z2326,(R Z6482 u28 28),Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z7100 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z606,(R Z4837 u8 8),Z606,Z606⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5990,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6616,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R Z7355 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5031,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R Z6123 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),Z6729,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3545,(R Z7529 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z7564 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R Z5080 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1970 102),Z6159,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2787 102),(R Z6798 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,Z7722,(R u65 Z225 65)⟩,⟨Z1168,(R Z5371 u86 86),Z1168,Z1168⟩,⟨Z2203,(R (R Z6375 u88 88) u104 104),Z2203,Z2203⟩,⟨(R u63 Z3024 63),(R Z6957 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4745 u8 8),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1470,Z5823,Z1470,Z1470⟩,⟨Z2378,Z6535,Z2378,Z2378⟩,⟨Z3203,Z7131,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),(R Z4891 u8 8),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6027,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6648 u104 104),Z2594,Z2594⟩,⟨(R u127 Z3299 127),(R Z7430 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R (R Z7636 u28 28) u104 104),(R u65 Z65 65)⟩,⟨Z917,Z5127,Z917,Z917⟩,⟨Z2022,Z6260,Z2022,Z2022⟩,⟨(R u127 Z2849 127),(R Z6827 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z275,Z3875,Z7758,Z275⟩,⟨Z1235,(R Z5416 u86 86),Z1235,Z1235⟩,⟨Z2240,Z6407,Z2240,Z2240⟩,⟨(R Z3093 u28 28),(R Z6994 u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4767 u8 8),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,Z5855,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6562,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3223,Z7163,Z3223,Z3223⟩⟩,⟨⟨Z705,Z4915,Z705,Z705⟩,⟨(R Z1789 u36 36),Z6064,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,Z6679,Z2652,Z2652⟩,⟨Z3372,(R Z7499 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R (R Z7670 u28 28) u104 104),(R u65 Z118 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z5183,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2121,Z6308,Z2121,Z2121⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6868 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4007 u8 8),Z7833,(R u79 Z340 79)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),Z5502,(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨(R u100 Z2277 100),(R Z6450 u28 28),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3114,Z7071,Z3114,Z3114⟩⟩,⟨⟨(R Z588 u28 28),(R Z4807 u8 8),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1520,Z5954,Z1520,Z1520⟩,⟨(R u49 Z2509 49),Z6592,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R Z7318 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4951 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1860 100),Z6094,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u84 Z2688 84),Z6708,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3498,(R (R Z7515 u88 88) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3763,(R Z7687 u28 28),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1078,(R Z5347 u86 86),Z1078,Z1078⟩,⟨(R u42 Z2144 42),Z6344,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2958 113),(R Z6918 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4304 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,Z5661,Z1393,Z1393⟩,⟨Z2344,(R Z6490 u28 28),Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z7110 u28 28),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z612,(R Z4847 u8 8),Z612,Z612⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5998,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),Z6622,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),(R Z7382 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),Z5042,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),Z6130,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2733 113),Z6737,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3551,(R Z7542 u88 88),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R (R Z7571 u28 28) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z789 79),(R Z5085 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6164,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2796 102),(R Z6805 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,Z7730,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R Z5395 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2212,(R Z6388 u88 88),Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R Z6972 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R Z4749 u8 8),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1481,Z5827,Z1481,Z1481⟩,⟨(R u102 Z2388 102),(R Z6543 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3211,Z7135,Z3211,Z3211⟩⟩,⟨⟨Z680,(R Z4895 u8 8),Z680,Z680⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6032,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6656,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,(R Z7437 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3670,(R Z7641 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 Z949 84),Z5137,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2028 u104 104),Z6282,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,Z6833,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z286 102),Z3880,Z7763,(R u102 Z286 102)⟩,⟨Z1277,Z5441,Z1277,Z1277⟩,⟨(R u42 Z2245 42),(R Z6423 u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3097 u28 28),(R Z7020 u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4788 u8 8) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u26 Z1507 26),Z5859,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2475,Z6567,Z2475,Z2475⟩,⟨Z3227,Z7169,Z3227,Z3227⟩⟩,⟨⟨Z711,Z4919,Z711,Z711⟩,⟨(R u100 Z1799 100),Z6070,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6688,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3380,(R (R Z7503 u28 28) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R Z7674 u28 28),(R u65 Z129 65)⟩,⟨Z1023,Z5191,Z1023,Z1023⟩,⟨(R Z2130 u106 106),Z6314,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2917 49),Z6881,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4037 u8 8),Z7839,(R u79 Z346 79)⟩,⟨Z1341,Z5507,Z1341,Z1341⟩,⟨Z2287,(R Z6456 u28 28),Z2287,Z2287⟩,⟨Z3120,(R Z7085 u88 88),Z3120,Z3120⟩⟩,⟨⟨Z593,(R Z4811 u8 8),Z593,Z593⟩,⟨Z1542,Z5970,Z1542,Z1542⟩,⟨(R u49 Z2520 49),Z6599,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3254 127),(R Z7341 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4987,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6100,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6713,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3506,(R Z7519 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3769,Z7693,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1085,(R Z5351 u86 86),Z1085,Z1085⟩,⟨(R u42 Z2148 42),(R Z6350 u88 88),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u26 Z2978 26),(R Z6932 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4636,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1428 84),Z5702,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u42 Z2349 42),Z6496,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3175,(R Z7114 u28 28),Z3175,Z3175⟩⟩,⟨⟨Z616,(R Z4855 u8 8),Z616,Z616⟩,⟨(R Z1629 u28 28),Z6008,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2547 49),Z6628,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),(R (R Z7399 u28 28) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5047,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z6136,Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6747,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3569,(R (R Z7548 u88 88) u104 104),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37811 ok37811)
