import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s36768 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408193) (lf 990902974870536204) (lf 90117)) (node (lf 12953329821) (lf 702640711807500304) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285601153036) (lf 1135002771931168814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194345) (lf 860285396503117862) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 3375473) (lf 972892978165727252) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 810733698323546136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191327264458147414166) (lf 8855337975369133785142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 1098983324787834936) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 138551552344088) (lf 14496399402) (lf 10403094675)) (node (lf 35737953542169) (lf 1117002666804314136) (lf 35737953542169) (lf 35737953542169)) (node (lf 23623073824) (lf 109956800544840) (lf 23623073824) (lf 23623073824)) (node (lf 114852675792889672658419804) (lf 118756382703624) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 1080971125838446656) (lf 1044943972181000252) (lf 6107389979)) (node (lf 1728707) (lf 8855301932278463594524) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820872) (lf 1004413776705437704) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3383707) (lf 9002956938666584981512) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3342663) (lf 134148204101644) (lf 1089541)) (node (lf 100617059360903) (lf 7084360451406527102992) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955221397648) (lf 837768491838160948) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577896691) (lf 105015306240042) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143965709) (lf 3187075) (lf 91263491981350) (lf 42333143965709)) (node (lf 33538661834773) (lf 900815587817930776) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765696388745191374874) (lf 864793388137316410) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775554793) (lf 1004418178912763974) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46730922074117) (lf 878301994572759086) (lf 97863783120946) (lf 46730922074117)) (node (lf 136352328261814) (lf 131948912214040) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990887) (lf 1135020364117164108) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 747672308961034248) (lf 1007727) (lf 1007727))) (node (node (lf 51129505521677) (lf 119859854393420) (lf 1044956066809086012) (lf 51129505521677)) (node (lf 118210990497927) (lf 963856087936303132) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960523) (lf 14965620748) (lf 7449960523) (lf 7449960523)) (node (lf 3277077) (lf 118757188075532) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 801722101559345172) (lf 4764917767)) (node (lf 10994520702000933650442) (lf 837748700628860944) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361377491) (lf 9150485879449511854132) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 860288695843356722) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 1098969576328626214) (lf 5301985295)) (node (lf 134702591025301) (lf 981883680853491736) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 1135009369000935482) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 122610043732050) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 98966516703364) (lf 878307492533633076) (lf 9003056040948131495986) (lf 98966516703364)) (node (lf 35738222026781) (lf 8855220867485170778140) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 1080983764853276756) (lf 1892455) (lf 1892455)) (node (lf 1958079) (lf 9002812823478508863496) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 138551552344148) (lf 945866979670638666) (lf 270359)) (node (lf 13490512009) (lf 7084369475098456277038) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845590604) (lf 12818677772) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3490079) (lf 115454224187404) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852209159) (lf 3514795) (lf 9002839851673342902292) (lf 40133852209159)) (node (lf 1581231) (lf 9150485859658302554128) (lf 1581231) (lf 1581231)) (node (lf 12544308438262509879316) (lf 9150666023434607001652) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298276040563618513076) (lf 1098983324385181746) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784712) (lf 107214061027352) (lf 909828284765110314) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 102260219002904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 1135012667535753280) (lf 6241755165) (lf 6241755165)) (node (lf 16846315707) (lf 1098999268176199772) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301653) (lf 878307492936286266) (lf 909828287046959160) (lf 31337759301653)) (node (lf 516143) (lf 8855256896282189807644) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 105012487356424) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 74774038937608) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 864770297587499024) (lf 1098993765584830546) (lf 1826967)) (node (lf 129207314768011) (lf 9150449847353957941294) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 909832138022010900) (lf 16175194287) (lf 16175194287)) (node (lf 3326259) (lf 118759604289548) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 9518673074317735018500) (lf 3522881) (lf 118761349333004) (lf 9518673074317735018500)) (node (lf 352291) (lf 9297861653864642740240) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 9150666020136072118318) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 105014501015590) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033271307) (lf 3506545) (lf 9002956945263654748180) (lf 5033271307)) (node (lf 102816485367955) (lf 900805692213133336) (lf 102816485367955) (lf 102816485367955)) (node (lf 136903762043081) (lf 1116992771199696950) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781943) (lf 122609103093820) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 1099005860212703274) (lf 14161207443)) (node (lf 66524279119897) (lf 117653516156952) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 1135017065582264392) (lf 843877) (lf 843877)) (node (lf 139105067245789) (lf 1098953083653816328) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698127515) (lf 927851487487967304) (lf 118760812396604) (lf 14698127515)) (node (lf 1459221260487163908) (lf 900805693018800156) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 136904835899593) (lf 1004423672310235144) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 1098997065461956616) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 972868788909555732) (lf 1409392645)) (node (lf 126456052433063) (lf 810727103401459728) (lf 126456052433063) (lf 126456052433063)) (node (lf 1728595) (lf 7379562419573154644020) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 12818284586) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797112474236461066) (lf 3416479) (lf 801731997163995174) (lf 9887797112474236461066)) (node (lf 64325524332597) (lf 963865983540641816) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439131) (lf 9298023806540972556346) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775325369) (lf 108864469827654) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980732527781374738436) (lf 107214061273134) (lf 9002902918560800620594) (lf 83418980732527781374738436)) (node (lf 67624059232299) (lf 1135024762163740696) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990851) (lf 136347495596108) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 8560036922513145774088) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 138551552344140) (lf 1099005860212703292) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 1134992876326518812) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 122607894986764) (lf 16846250187) (lf 16846250187)) (node (lf 3424537) (lf 801731996492808204) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 972875385979420692) (lf 11208302727)) (node (lf 1433647) (lf 7379562399781945344016) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 981883680853688372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 891817741525762098) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222795) (lf 864770297587589136) (lf 9002956955159259398182) (lf 11745222795)) (node (lf 31339772796967) (lf 837769590141796376) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 9298276008120105762874) (lf 8389369947) (lf 8389369947)) (node (lf 9445854496202495295672) (lf 122609640243282) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3691192343) (lf 1080971125033140276) (lf 945857082320977976) (lf 3691192343)) (node (lf 68723570860061) (lf 6862999529118679597084) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 1135039055815114836) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 7748461248061741924360) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 1135024766928781398) (lf 990902975944425546) (lf 188431)) (node (lf 14564270217) (lf 9297978763947629002798) (lf 14564270217) (lf 14564270217)) (node (lf 7584211047) (lf 860278798225293332) (lf 7584211047) (lf 7584211047)) (node (lf 3162411) (lf 97860561813516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 990873288056471572) (lf 40133852274697)) (node (lf 1581201) (lf 1080943082922934288) (lf 1581201) (lf 1581201)) (node (lf 1540295949585891398) (lf 837769591349788726) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1135043461982748852) (lf 891817741928415288) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1319057) (lf 107214866432024) (lf 101162317971498) (lf 1319057)) (node (lf 1515577) (lf 900825483422728216) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 9298086860234290741312) (lf 68725718491165) (lf 68725718491165)) (node (lf 9298289549712696230074) (lf 1099005865245966440) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84626873552489231146975240) (lf 963877535123947578) (lf 945857084065988664) (lf 84626873552489231146975240)) (node (lf 1564847) (lf 7379535384781250838556) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 1004393985495842824) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 8117459179931387346952) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 79170474541072) (lf 127557845221480) (lf 1318945)) (node (lf 1053962173196812426) (lf 9150485876150976970798) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 118760074805268) (lf 16040911023) (lf 16040911023)) (node (lf 3506487) (lf 1098979471933243404) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 127557845188620) (lf 1597573)) (node (lf 1876101) (lf 783705505100316688) (lf 1876101) (lf 1876101)) (node (lf 13893165199) (lf 7084369478396991160372) (lf 13893165199) (lf 13893165199)) (node (lf 7986913395) (lf 1004418176765280294) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 3309941) (lf 1098997066267262996) (lf 13624270987)) (node (lf 1089973376620331187) (lf 963856087935844376) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 136354006221000) (lf 1116992771199762486) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926621122665) (lf 122610311200828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7748434236364146507923) (lf 107212853313564) (lf 972878686527619122) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 138546787221528) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 1117002666804412488) (lf 942187) (lf 942187)) (node (lf 1153060609606975708) (lf 7305577260705321746440) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 1117002671837872200) (lf 990907372917112892) (lf 14698111115)) (node (lf 47834057990151) (lf 85767544733724) (lf 47834057990151) (lf 47834057990151)) (node (lf 1080992019110461640) (lf 122604674187272) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375377) (lf 9003056017858387312648) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122437) (lf 3408207) (lf 828743699055067156) (lf 1122437)) (node (lf 3825524745) (lf 6863008529720864587792) (lf 3825524745) (lf 3825524745)) (node (lf 50033483997203) (lf 7896071253637961613364) (lf 50033483997203) (lf 50033483997203)) (node (lf 16309182643) (lf 122609640030250) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 3383707) (lf 7748461264554416341030) (lf 1140973579)) (node (lf 12416622771) (lf 1135002771930857496) (lf 12416622771) (lf 12416622771)) (node (lf 138003407855819) (lf 927843783054819386) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238745) (lf 1004418179181199434) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 83418980840616371656237060) (lf 981891932828155950) (lf 945853785531105330) (lf 83418980840616371656237060)) (node (lf 94905178124558541550600218) (lf 1117024657037197336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 1135026961187029068) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 74770817564680) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 1080977173353726030) (lf 118760544239686) (lf 121506572230805)) (node (lf 1646665) (lf 9298275991627431346204) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 115461539381260) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391773) (lf 945847186716147724) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 9002812830075578630164) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 7896071233846752313360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995624981) (lf 927840484922605620) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187076642734132) (lf 1004418177570586674) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892968591) (lf 107212048072720) (lf 8560280133385698639910) (lf 13892968591)) (node (lf 101717107957911) (lf 100061195714584) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 9150485886046581620800) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 127558315868264) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 900827140072210486) (lf 101162318004280) (lf 5838921751)) (node (lf 68723570810909) (lf 810733700471226396) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 9150666044325327929434) (lf 6912794663) (lf 6912794663)) (node (lf 1056889) (lf 828737105475076104) (lf 1056889) (lf 1056889))) (node (node (lf 1319055) (lf 1117024662070427760) (lf 990910679370924114) (lf 1319055)) (node (lf 50033081294923) (lf 9297996778346138517550) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 860285395295158292) (lf 7449960495) (lf 7449960495)) (node (lf 3359023) (lf 990889780730806284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110510650499207) (lf 3211625) (lf 972886381095862292) (lf 110510650499207)) (node (lf 131954281660560) (lf 963849490866536464) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748167) (lf 7379562420672666271798) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1004418177973239864) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 13086851096) (lf 120952453562410) (lf 3422724115)) (node (lf 66524279136309) (lf 963875879145439256) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297944732) (lf 1116998268757901376) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727732019261) (lf 747672307484426248) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330428900450345598984) (lf 900827140743299136) (lf 118759604715576) (lf 10330428900450345598984)) (node (lf 96718788228421268288241696) (lf 9150422815860589019164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274569) (lf 1004400582565707784) (lf 7047274569) (lf 7047274569)) (node (lf 3227907) (lf 972888579313844232) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 1116971880478343184) (lf 9003056064037875679324) (lf 270365)) (node (lf 5167996941) (lf 1135002771931103278) (lf 5167996941) (lf 5167996941)) (node (lf 62129856946281) (lf 1044940126843371540) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440955) (lf 120952453562380) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 120953527566348) (lf 1204363)) (node (lf 3691372583) (lf 9150368766067990708240) (lf 3691372583) (lf 3691372583)) (node (lf 16174932113) (lf 9150404814656219037748) (lf 16174932113) (lf 16174932113)) (node (lf 7986896979) (lf 105014501408806) (lf 7986896979) (lf 7986896979))) (node (node (lf 42332338626571) (lf 3424633) (lf 1044916484659019796) (lf 42332338626571)) (node (lf 1482805) (lf 810743593928343576) (lf 1482805) (lf 1482805)) (node (lf 67626206978123) (lf 9150666024534118629430) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515448) (lf 14966161468) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46730922074131) (lf 981891931620196380) (lf 891810587452342322) (lf 46730922074131)) (node (lf 136902151184565) (lf 1117005965339246616) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925349) (lf 9298276015816687157320) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 8559955857719852957704) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 13086916684) (lf 120960775323708) (lf 15944730714125)) (node (lf 12027736550504451858438) (lf 1134992876326453276) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925227) (lf 122605478772748) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 828743699054886924) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3162451) (lf 1044916484390076436) (lf 1543577607)) (node (lf 162734700691494) (lf 8855256889685120040976) (lf 162734700691494) (lf 162734700691494)) (node (lf 63228026183699) (lf 9298023803242437673012) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528306159701) (lf 127556167467050) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154239499) (lf 3539327) (lf 118758396362790) (lf 3154239499)) (node (lf 16443154611) (lf 900818886352863256) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029675210) (lf 1116994970222952506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 122609103372362) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 1135014320159031342) (lf 118759202062386) (lf 85771907383428)) (node (lf 137451705688242) (lf 6715398554930970476572) (lf 137451705688242) (lf 137451705688242)) (node (lf 958565) (lf 1080977167783460942) (lf 958565) (lf 958565)) (node (lf 2023663) (lf 6789203534629336137736) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 119859854393428) (lf 1044943972449714246) (lf 990879889489084564)) (node (lf 7047028745) (lf 810743596075876398) (lf 7047028745) (lf 7047028745)) (node (lf 110016824881924623630630988) (lf 120959097602060) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3522845) (lf 1098969576328445964) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3408225) (lf 972878684514353172) (lf 1122313)) (node (lf 16040452263) (lf 9298023783451228373008) (lf 16040452263) (lf 16040452263)) (node (lf 7852499029) (lf 1080962874132299828) (lf 7852499029) (lf 7852499029)) (node (lf 139104933028069) (lf 1044940128856637490) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18143082815497) (lf 1080971122617221136) (lf 945853783786012714) (lf 18143082815497)) (node (lf 100617327796375) (lf 1135007169977434136) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 963875879145537600) (lf 6241820749) (lf 6241820749)) (node (lf 16980599019) (lf 134155385634932) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 891813888537444408) (lf 14429642887)) (node (lf 11658900736126696718364) (lf 6863008536317934354460) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15638257831) (lf 122608834625599) (lf 15638257831) (lf 15638257831)) (node (lf 1056833) (lf 945830694041911304) (lf 1056833) (lf 1056833))) (node (node (lf 1269903) (lf 783705503086870544) (lf 990907373990936658) (lf 1269903)) (node (lf 12175328519691929477130) (lf 864786791604420654) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 110620845065368920025317422) (lf 81368088805396) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162419) (lf 101159096745996) (lf 3162419) (lf 3162419)))) (node (node (node (lf 900799099506311300) (lf 3309933) (lf 972888580119150612) (lf 900799099506311300)) (node (lf 63225610002451) (lf 8855401004873196158992) (lf 63225610002451) (lf 63225610002451)) (node (lf 119311441649815) (lf 8855301946572114755638) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 990896933730746424) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 119859854393368) (lf 945866977925742634) (lf 3422773267)) (node (lf 3825655833) (lf 1135012667535654936) (lf 3825655833) (lf 3825655833)) (node (lf 1827035) (lf 9298140903429819285568) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 74770817318920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 105558753935395) (lf 1044936275868319800) (lf 6107144219)) (node (lf 17248559289) (lf 7600923335263932383260) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642313) (lf 105012487749640) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 972892977360420872) (lf 3293443) (lf 3293443))) (node (node (lf 4362346513) (lf 6715317483540607893520) (lf 4362346513) (lf 4362346513)) (node (lf 7315628109) (lf 963865983540953134) (lf 7315628109) (lf 7315628109)) (node (lf 1657386792662171752) (lf 1098983322371915796) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3309885) (lf 1044943972181000204) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 1044946171204288524) (lf 155653)) (node (lf 12953329809) (lf 702640712344371216) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 8855401021365870575662) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1004400584578973734) (lf 16175194345) (lf 16175194345))) (node (node (lf 1006739467) (lf 3441009) (lf 8117513229723985657876) (lf 1006739467)) (node (lf 102816619602099) (lf 819740897712504856) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571222) (lf 100061195894838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 1099000916973879352) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 134154915053610) (lf 12013707411)) (node (lf 66524816023605) (lf 1135017065582231576) (lf 66524816023605) (lf 66524816023605)) (node (lf 193522637176864) (lf 963880277192048712) (lf 193522637176864) (lf 193522637176864)) (node (lf 114852675792889672658288700) (lf 990866690986311688) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 1116998268757737507) (lf 108858899480636) (lf 10537361555)) (node (lf 5704884297) (lf 9150449837458353291292) (lf 5704884297) (lf 5704884297)) (node (lf 136905372803303) (lf 945860934235734024) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211529) (lf 990910674404868104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3424585) (lf 6567788569145960087572) (lf 872488965)) (node (lf 127005875364007) (lf 7379508356586416799760) (lf 127005875364007) (lf 127005875364007)) (node (lf 16107815056) (lf 837768492375031860) (lf 16107815056) (lf 16107815056)) (node (lf 16846332147) (lf 122607492284458) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 91266713206822) (lf 9887580933094851559428)) (node (lf 64325524299827) (lf 95662612267032) (lf 64325524299827) (lf 64325524299827)) (node (lf 12765696388745191309338) (lf 864793388674187322) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905775554777) (lf 122610043633734) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801155093) (lf 878304193596047406) (lf 1098976173398392882) (lf 46732801155093)) (node (lf 136352328261812) (lf 136347495596056) (lf 136352328261812) (lf 136352328261812)) (node (lf 1892547) (lf 117653516222540) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 7305658325498614562824) (lf 974959) (lf 974959))) (node (node (lf 33537050976269) (lf 131954482479180) (lf 120953527566396) (lf 33537050976269)) (node (lf 127008023109831) (lf 981870486714220572) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960491) (lf 105015306240012) (lf 7449960491) (lf 7449960491)) (node (lf 3293461) (lf 990873288056143884) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 7305712375291212873748) (lf 4765048839)) (node (lf 10994736881380318601250) (lf 837748701165731856) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953375891) (lf 9298059832039456702516) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306045013) (lf 1004403883919212594) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731956875) (lf 810727101253836816) (lf 8560181054193896308774) (lf 9731956875)) (node (lf 16443154581) (lf 1080962874132037656) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 9298140900131284402234) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812229816) (lf 1004423677276291154) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 107214463991860) (lf 1098976173398786098) (lf 1237015)) (node (lf 68723839311931) (lf 9150368772665060474908) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 1117012562409111636) (lf 7449944167) (lf 7449944167)) (node (lf 9445859000902036996286) (lf 828737102253850632) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 981902379597906006) (lf 1044953874362597450) (lf 270351)) (node (lf 128107668906183) (lf 819750794793762862) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429788193594314358860) (lf 14966161420) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3522847) (lf 14495858700) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1140924421) (lf 3539297) (lf 891794094777925652) (lf 1140924421)) (node (lf 1433745) (lf 9298059812248247402512) (lf 1433745) (lf 1433745)) (node (lf 1761367) (lf 9298239976024551850036) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863540) (lf 1099000916571226162) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971768328) (lf 107214463729688) (lf 945857082320945194) (lf 1224996691971768328)) (node (lf 9076653869361651925142) (lf 1080966172666970136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 927847081992372288) (lf 8389369885) (lf 8389369885)) (node (lf 16846250203) (lf 1099000919389798492) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143619751945) (lf 107214866579514) (lf 972892980581646392) (lf 18143619751945)) (node (lf 1581247) (lf 9150404801462079504412) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 122604673400840) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 1098953083654209544) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 900799095143333904) (lf 1044956074325377116) (lf 1564815)) (node (lf 1053962173398212802) (lf 9298023799943902789678) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 1004413777510744084) (lf 16040943823) (lf 16040943823)) (node (lf 3506485) (lf 990893079265738764) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1044950569250865164) (lf 1106053)) (node (lf 417827) (lf 6641611572038928285712) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 9298239972726016966702) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 122606687060006) (lf 1974505) (lf 1974505))) (node (node (lf 2885804043) (lf 3539313) (lf 990910675210174484) (lf 2885804043)) (node (lf 133603213615283) (lf 85767007469592) (lf 133603213615283) (lf 133603213615283)) (node (lf 136354006221000) (lf 1135007169977614390) (lf 136354006221000) (lf 136354006221000)) (node (lf 16577650871) (lf 122609640030268) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 864776894657355804) (lf 134148204101674) (lf 12013756563)) (node (lf 4362543129) (lf 119852807847960) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 8043708267617806041160) (lf 876645) (lf 876645)) (node (lf 141304224719069) (lf 6567707497755597504520) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 109964249694280) (lf 1044946171204288572) (lf 12550627475)) (node (lf 1459221260487196676) (lf 8855337961075482624028) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 136905372803273) (lf 1044940126038065160) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260685) (lf 8560280116893024223240) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3342667) (lf 8117315071340380995604) (lf 106501)) (node (lf 126455515504774) (lf 8855247882485865283600) (lf 126455515504774) (lf 126455515504774)) (node (lf 50033618231379) (lf 864790089602433076) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 14965768234) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 801732000385220646) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 981880382318559256) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 900822185156345914) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 122608834936902) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 83418980840616371656237074) (lf 927848737299611694) (lf 7748542335944778924082) (lf 83418980840616371656237074)) (node (lf 32439015923739) (lf 1080983764853276696) (lf 32439015923739) (lf 32439015923739)) (node (lf 1089999768121016514) (lf 138546787287116) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105583) (lf 747672312182259720) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 113262784577614) (lf 134148204101692) (lf 85837127537679366701088780)) (node (lf 8486430125394151096454) (lf 9298140883638609985564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 137454927306954) (lf 12818284556) (lf 137454927306954) (lf 137454927306954)) (node (lf 3473689) (lf 828753594659684364) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 8117369114535909539860) (lf 13355786375)) (node (lf 25841409253391) (lf 864770298393133072) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970752647314) (lf 1080962874132234292) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389300) (lf 1004411580500721714) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706443) (lf 878307490117713936) (lf 990910676418134054) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 864791188308672536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 900825483691229248) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 1098993770618060882) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1135014320561684532) (lf 118759604322360) (lf 5838675991)) (node (lf 35738221977629) (lf 7084360458003596869660) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927751) (lf 1135043453861691476) (lf 7449927751) (lf 7449927751)) (node (lf 1056893) (lf 972878683709046792) (lf 1056893) (lf 1056893))) (node (node (lf 10551816850932691550222) (lf 1080983770423492698) (lf 9003002010946742485066) (lf 10551816850932691550222)) (node (lf 15638012041) (lf 7084387489496965791790) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 1004393986301149204) (lf 7584211023) (lf 7584211023)) (node (lf 3244331) (lf 891810587452260364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4899086345) (lf 3260771) (lf 1044916484390223892) (lf 4899086345)) (node (lf 1974465) (lf 1116971880478769168) (lf 1974465) (lf 1974465)) (node (lf 1540278906820018198) (lf 7600896327959819272246) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2023543) (lf 1004411580903374904) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 105557411520536) (lf 1098979471933243434) (lf 1204243)) (node (lf 35737953558581) (lf 105558217064472) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766813) (lf 963875879145603136) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 1099005867393450088) (lf 2072701) (lf 2072701))) (node (node (lf 10330320810210796666888) (lf 1080971125435793466) (lf 9002956965054864048184) (lf 10330320810210796666888)) (node (lf 1581121) (lf 837755297698627612) (lf 1581121) (lf 1581121)) (node (lf 62129454243913) (lf 105012487602184) (lf 62129454243913) (lf 62129454243913)) (node (lf 3187075) (lf 891787500258377736) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 963849490866044944) (lf 1099005866923688040) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 95663149383726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 122610043224084) (lf 16040714415) (lf 16040714415)) (node (lf 3522871) (lf 108856349261836) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 14496399372) (lf 1138823)) (node (lf 15369412741) (lf 7600842263873569800208) (lf 15369412741) (lf 15369412741)) (node (lf 8781650092016033906830) (lf 819754093328646196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 122610043371558) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624369291) (lf 3342709) (lf 8560280123490093989908) (lf 13624369291)) (node (lf 1089971177462849682) (lf 1080949679992307736) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16644776136) (lf 1135007169977679926) (lf 16644776136) (lf 16644776136)) (node (lf 66528306077753) (lf 127550328660028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 927848736091652124) (lf 8560118010396182773810) (lf 1220629)) (node (lf 106115288719541) (lf 113255335444504) (lf 106115288719541) (lf 106115288719541)) (node (lf 942115) (lf 1135017065582329928) (lf 942115) (lf 942115)) (node (lf 140754468946140) (lf 7748299118475156291592) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698373275) (lf 1135017070347386952) (lf 1044950569250865212) (lf 14698373275)) (node (lf 56630687883271) (lf 981870486714155036) (lf 56630687883271) (lf 56630687883271)) (node (lf 1117020816129425608) (lf 1098983321566609416) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408145) (lf 1098953083654602760) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1220741) (lf 3457359) (lf 81367887331348) (lf 1220741)) (node (lf 7046897703) (lf 7084369458605781860368) (lf 7046897703) (lf 7046897703)) (node (lf 63228026216531) (lf 8043645206227906461748) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 14497079338) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973575) (lf 3408255) (lf 972878685722312742) (lf 1140973575)) (node (lf 101716973740181) (lf 819754091852234776) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 102260219150394) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238713) (lf 122610043666506) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99516339626131) (lf 1080971124630487086) (lf 9002956961756329164850) (lf 99516339626131)) (node (lf 94905178124557991190806554) (lf 1135039055815114776) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 860261) (lf 1117024657037197388) (lf 860261) (lf 860261)) (node (lf 2056431) (lf 118756382949384) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 1117005970372755534) (lf 1098997069622706246) (lf 121506840682645)) (node (lf 7047028807) (lf 7084360467899201519662) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930661) (lf 122609640030220) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440925) (lf 118758396182540) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 828743699323617300) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 8043645186436697161744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433491) (lf 8855364995867386429492) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028083) (lf 118760075051058) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 1044926380263669798) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 981884780365135896) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 9298059838636526469184) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255266907) (lf 14497079404) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159251) (lf 107214598144054) (lf 1098979471933276216) (lf 12282159251)) (node (lf 11658630518499585720348) (lf 8855247889082935050268) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040927463) (lf 9298276037806919712880) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 9002839845076273135624) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 1135039060579942512) (lf 118761349546066) (lf 1564833)) (node (lf 58829979639883) (lf 7379562416274619760686) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927759) (lf 1004400583371014164) (lf 7449927759) (lf 7449927759)) (node (lf 3408175) (lf 1044932977064558604) (lf 3408175) (lf 3408175)))) (node (node (node (lf 110510650499205) (lf 3178861) (lf 8560181044298291658772) (lf 110510650499205)) (node (lf 1466419) (lf 1080943082922999824) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 864791189114060854) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 118759604346936) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 113262784528408) (lf 127550328635434) (lf 5570207763)) (node (lf 4362543159) (lf 981890277923356696) (lf 4362543159) (lf 4362543159)) (node (lf 138553297944732) (lf 1135012667535818816) (lf 138553297944732) (lf 138553297944732)) (node (lf 70926889558125) (lf 74769609359368) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345582600) (lf 105558217064483) (lf 1098997068683182136) (lf 10330428900450345582600)) (node (lf 11806492703664705601568) (lf 9297996768450533867548) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 860288693024784392) (lf 66528037642341) (lf 66528037642341)) (node (lf 3252619) (lf 8560199052099731406856) (lf 3252619) (lf 3252619))) (node (node (lf 2214797329) (lf 1134986279256260624) (lf 1098999263142969436) (lf 2214797329)) (node (lf 59929625469003) (lf 927837186387722286) (lf 59929625469003) (lf 59929625469003)) (node (lf 70926084186217) (lf 1044957719029415956) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506491) (lf 127550328635404) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 1098999263142838284) (lf 1597579)) (node (lf 6912598055) (lf 9297942718657935556624) (lf 6912598055) (lf 6912598055)) (node (lf 16174882961) (lf 9297978767246163886132) (lf 16174882961) (lf 16174882961)) (node (lf 7986896947) (lf 122606687453222) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143932939) (lf 3449251) (lf 9003056024455457079316) (lf 42333143932939)) (node (lf 33538930286643) (lf 819750793317302296) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072694859) (lf 9298239977124063477814) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872496543863466164280) (lf 134153237332028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190509587) (lf 1080971123422527516) (lf 118759201669170) (lf 46731190509587)) (node (lf 105565532897460) (lf 1135020364117164056) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 113255335444556) (lf 1990885) (lf 1990885)) (node (lf 1056887) (lf 666607518889443336) (lf 1056887) (lf 1056887))) (node (node (lf 33537051025421) (lf 117653516156963) (lf 127557845188668) (lf 33537051025421)) (node (lf 118211393167559) (lf 927827290783072284) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449976939) (lf 105014500835340) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 81367887151116) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 81371108556820) (lf 2617319431)) (node (lf 1333122668064718856) (lf 9150404794865009737744) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12470512453668972429395) (lf 900818886621462580) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727329415253) (lf 14966161450) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5301723147) (lf 109964249595939) (lf 990883183661121574) (lf 5301723147)) (node (lf 134702322573461) (lf 98961147199512) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191345281055680184474) (lf 1135009369000869946) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956054201) (lf 1098989372571549770) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 98966516703378) (lf 878301994975412276) (lf 1098997068280528946) (lf 98966516703378)) (node (lf 1126004372998078618) (lf 7084333436405832597532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443580645) (lf 1135020364117213262) (lf 16443580645) (lf 16443580645)) (node (lf 2023647) (lf 801715504489578504) (lf 2023647) (lf 2023647))) (node (node (lf 120957017759898) (lf 131948912214051) (lf 9003056051943247773766) (lf 120957017759898)) (node (lf 1477237857281687560) (lf 8855247898978539700270) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13429788193594314408036) (lf 122610311200780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359007) (lf 97859890659340) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 8117396136133673811988) (lf 13745036271623)) (node (lf 16040452239) (lf 900799095412162576) (lf 16040452239) (lf 16040452239)) (node (lf 6241820693) (lf 1116991671688134708) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028021) (lf 1044957721042681906) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035172900632860393480) (lf 1116999919636250640) (lf 118759201587242) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 864793387331960856) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 981890277923455040) (lf 8389369941) (lf 8389369941)) (node (lf 16980599003) (lf 1044956072647655516) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 981891933365026870) (lf 9002902921859335503928) (lf 14429905047)) (node (lf 532543) (lf 7084369465202851627036) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 122609103093823) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 118756383096840) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564827) (lf 810727101253746704) (lf 9003002015344788996178) (lf 1564827)) (node (lf 129207314800843) (lf 7896071250339426730030) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 105013293056020) (lf 16175194347) (lf 16175194347)) (node (lf 3227955) (lf 891813885987192844) (lf 3227955) (lf 3227955)))) (node (node (node (lf 109960357789828) (lf 3342701) (lf 8560199058696801173524) (lf 109960357789828)) (node (lf 63225878437907) (lf 9150666003643397701648) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804250415255) (lf 9150449851752004452406) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130803) (lf 1044940129259290680) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570256915) (lf 131948911812632) (lf 1098989367538040874) (lf 5570256915)) (node (lf 8120639543) (lf 109956263641112) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 9150666030031676768320) (lf 1827031) (lf 1827031)) (node (lf 68727329366077) (lf 891787497707765768) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 107215269298240) (lf 9003056044246666379320) (lf 3959644179)) (node (lf 1153027620231119008) (lf 864776895999770652) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098345) (lf 122604673794056) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 8117513223126915891208) (lf 3318163) (lf 3318163))) (node (node (lf 270353) (lf 6862891436130552741904) (lf 270353) (lf 270353)) (node (lf 6241755149) (lf 981880382318870574) (lf 6241755149) (lf 6241755149)) (node (lf 1657395039200723052) (lf 1099000914557960212) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3326269) (lf 1098987168514752524) (lf 3326269) (lf 3326269)))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 111057922768908) (lf 286725)) (node (lf 105563922071696) (lf 7895909104260166680592) (lf 105563922071696) (lf 105563922071696)) (node (lf 1504262753983479822) (lf 9150548926545760272430) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1974511) (lf 860288695038050342) (lf 1974511) (lf 1974511))) (node (node (lf 1812045835) (lf 3457393) (lf 8560235087493820203028) (lf 1812045835)) (node (lf 100617462112403) (lf 837755296490422296) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061472918) (lf 963870381587398710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 108864469516348) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 878300893853155356) (lf 1098999263142838314) (lf 14161191059)) (node (lf 3825639449) (lf 113254932774936) (lf 3825639449) (lf 3825639449)) (node (lf 193522637176864) (lf 1080973869248512072) (lf 193522637176864) (lf 193522637176864)) (node (lf 114852675792889672121417788) (lf 1044909887320064008) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 1116999922857476160) (lf 1098987168514752572) (lf 10537361547)) (node (lf 1459221260487196744) (lf 9298023790048298139676) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 136904835915977) (lf 1004418174752014344) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178765) (lf 1044953869933412360) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 747678906030800916) (lf 1409359877)) (node (lf 127005875298439) (lf 810727102864588816) (lf 127005875298439) (lf 127005875298439)) (node (lf 131955221397648) (lf 8855274923874838855732) (lf 131955221397648) (lf 131955221397648)) (node (lf 16443662547) (lf 105015708942378) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 1098969576328478758) (lf 81000833945388945089052676)) (node (lf 64324987412501) (lf 927837185984806936) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 8855301948771138011194) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554745) (lf 1004423676470984774) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46732801187861) (lf 878307492130979886) (lf 972886383109128242) (lf 46732801187861)) (node (lf 1531963) (lf 138546787287064) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 119852807913548) (lf 1990891) (lf 1990891)) (node (lf 14093889000144529899582) (lf 972868788104249352) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 51129237020685) (lf 136347495530531) (lf 1098999263142838332) (lf 51129237020685)) (node (lf 118211393151111) (lf 1080949679992766492) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 122607492284428) (lf 7181262891) (lf 7181262891)) (node (lf 3326229) (lf 81371108376588) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 7453286327881157722132) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 8855274904083629555728) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970954113218) (lf 98961684267060) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305913909) (lf 97860763222066) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956871) (lf 878301992559493136) (lf 909818391442309158) (lf 9731956871)) (node (lf 1098979476296319124) (lf 1116991671687872536) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869909) (lf 9150666026733141884986) (lf 6241869909) (lf 6241869909)) (node (lf 9187586568371679461560) (lf 1044950575089516626) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1677910035) (lf 963877534721294388) (lf 891813885987225656) (lf 1677910035)) (node (lf 33539064504349) (lf 9297942725255005323292) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 1135026961187029076) (lf 7986815079) (lf 7986815079)) (node (lf 2105473) (lf 7305739390291907379208) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 1080981571400237142) (lf 118760812675146) (lf 221207)) (node (lf 119310502125705) (lf 819750795330633774) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 134153237331980) (lf 1957999) (lf 1957999)) (node (lf 3375401) (lf 134148203560972) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1677795333) (lf 3162467) (lf 909808493555843092) (lf 1677795333)) (node (lf 1974447) (lf 79170474967056) (lf 1974447) (lf 1974447)) (node (lf 47834326425623) (lf 9298276004821570879540) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117027414004498612) (lf 105015708975160) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1187983) (lf 107214597963800) (lf 118759604289578) (lf 1187983)) (node (lf 9076653869361651826838) (lf 1116994970222805016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556749) (lf 8855365002464456196160) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 127556167499880) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338296188949) (lf 927848738104918074) (lf 8117513249515194957880) (lf 31338296188949)) (node (lf 1564859) (lf 9297978754052024352796) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 860268901815189512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952513) (lf 7748524298456525225992) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826959) (lf 79169937670160) (lf 120960775454812) (lf 1826959)) (node (lf 981897982089117834) (lf 900815588086579246) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 945860935041040404) (lf 16040943791) (lf 16040943791)) (node (lf 3359031) (lf 1044936275599491084) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1098993765584617484) (lf 1138821)) (node (lf 1482885) (lf 6715398548333900709904) (lf 1482885) (lf 1482885)) (node (lf 13893197967) (lf 9298276001523035996206) (lf 13893197967) (lf 13893197967)) (node (lf 2105585) (lf 1004411579695415334) (lf 2105585) (lf 2105585))) (node (node (lf 2885902347) (lf 3178869) (lf 1044953870738718740) (lf 2885902347)) (node (lf 102816619585683) (lf 927827290380009496) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564376776) (lf 9298086854736732602422) (lf 14564376776) (lf 14564376776)) (node (lf 2039929) (lf 14497079356) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 878307490923020316) (lf 828760191998033970) (lf 14161240211)) (node (lf 8120705081) (lf 131948912148504) (lf 8120705081) (lf 8120705081)) (node (lf 942183) (lf 981894675970031688) (lf 942183) (lf 942183)) (node (lf 1153060609606975708) (lf 6789068426640514777096) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 963880284506996808) (lf 111057922768956) (lf 14698111123)) (node (lf 1630279) (lf 9298059818845317169180) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 1044957718224109576) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293453) (lf 990866692060708872) (lf 3293453) (lf 3293453)))) (node (node (node (lf 172037) (lf 3391821) (lf 9002758786880050085908) (lf 172037)) (node (lf 126456052375686) (lf 9150395787665754980368) (lf 126456052375686) (lf 126456052375686)) (node (lf 63227757764691) (lf 7600923348458071916596) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315731) (lf 108864469516330) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797112474236461060) (lf 3539325) (lf 9002812839971183280166) (lf 9887797112474236461060)) (node (lf 64325524299797) (lf 1080959575597105176) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733373595) (lf 8855337977568157040698) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283609) (lf 1098987173548294214) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 83418980840614172431630340) (lf 107214061338670) (lf 909824988512075826) (lf 83418980840614172431630340)) (node (lf 67623924949035) (lf 1117012562409111576) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 981902372551442508) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 9002758780282980319240) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 963883583041880142) (lf 990910678565617734) (lf 85837127663781805736280084)) (node (lf 8486466154191170060422) (lf 9150666010240467468316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 14965768204) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490073) (lf 91263491948556) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 8560090972305744085012) (lf 11208351879)) (node (lf 61026049777679) (lf 7600923328666862616592) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056095482002) (lf 1116991671688069172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 909832140035276850) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222791) (lf 900827137522073616) (lf 1044953871946678310) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 900819985864507416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294605) (lf 900825484228100160) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615731) (lf 1099000918718709842) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691175955) (lf 878304194132918326) (lf 990893079265771576) (lf 3691175955)) (node (lf 68723839311925) (lf 7379508363183486566428) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449927719) (lf 9150666042126304673878) (lf 7449927719) (lf 7449927719)) (node (lf 8658067521) (lf 8117396129536604045320) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 1117012567442522202) (lf 1044946171472969802) (lf 1319067)) (node (lf 1044953874296258696) (lf 837765193303277614) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584210991) (lf 105013292908564) (lf 7584210991) (lf 7584210991)) (node (lf 3309867) (lf 945853783786012684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899151881) (lf 3309923) (lf 81371108704276) (lf 4899151881)) (node (lf 1974417) (lf 1134986279256686608) (lf 1974417) (lf 1974417)) (node (lf 1540295949585891350) (lf 8855274924974350483510) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8121147507) (lf 909832140437930040) (lf 8121147507) (lf 8121147507))) (node (node (lf 1543675923) (lf 107215269134360) (lf 111055640952874) (lf 1543675923)) (node (lf 3825655861) (lf 927847081589604376) (lf 3825655861) (lf 3825655861)) (node (lf 16913244378) (lf 981890277923520576) (lf 16913244378) (lf 16913244378)) (node (lf 68727732084845) (lf 134155384815724) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345598996) (lf 1116999922454822970) (lf 990910677626093624) (lf 10330428900450345598996)) (node (lf 11806208975238779568160) (lf 837755298235498524) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161895) (lf 122604673646600) (lf 7584161895) (lf 7584161895)) (node (lf 3195139) (lf 9002902895471056437256) (lf 3195139) (lf 3195139))) (node (node (lf 2214830097) (lf 981863889643962384) (lf 134154915053676) (lf 2214830097)) (node (lf 6241755211) (lf 1080959575597350958) (lf 6241755211) (lf 6241755211)) (node (lf 8855513644349823500462) (lf 990896931314827284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359035) (lf 111055640952844) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 134154915053580) (lf 1204359)) (node (lf 15302295684) (lf 783705505637187600) (lf 15302295684) (lf 15302295684)) (node (lf 16174932169) (lf 819754093865517108) (lf 16174932169) (lf 16174932169)) (node (lf 7852679251) (lf 1004423674323501094) (lf 7852679251) (lf 7852679251))) (node (node (lf 111061010333835) (lf 3252619) (lf 990873289130475540) (lf 111061010333835)) (node (lf 1089973376486105234) (lf 1116978477548142616) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1794139) (lf 8855401025763917086774) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 127556167467068) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15944596496403) (lf 107212853379100) (lf 828760195219259442) (lf 15944596496403)) (node (lf 136901614297269) (lf 981897974504865816) (lf 136901614297269) (lf 136901614297269)) (node (lf 13060808272824844976162) (lf 9150666034429723279432) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 139105000128732) (lf 972858892499451912) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 8043618171440365453450) (lf 113262784528460) (lf 115455969345596) (lf 8043618171440365453450)) (node (lf 12027664488512367419398) (lf 1080949679992700956) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1117024664621465800) (lf 1099000913752653832) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440913) (lf 81366679191564) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3490127) (lf 909808493555695636) (lf 1105927)) (node (lf 7046750217) (lf 819734302119346192) (lf 7046750217) (lf 7046750217)) (node (lf 50033618214931) (lf 8855301945472603127860) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 14967046186) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 3441023) (lf 828753598149492774) (lf 3154255887)) (node (lf 134702591025331) (lf 837768490630152216) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855771) (lf 963872580610654266) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641107641) (lf 1004423676739420234) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99516339626117) (lf 1116988373152940067) (lf 990910677223440434) (lf 99516339626117)) (node (lf 138001260109979) (lf 1135043453861691416) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 1135039055815114828) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 74774038790152) (lf 2056415) (lf 2056415))) (node (node (lf 87971467575444) (lf 1135020368882270286) (lf 8560280150977884684358) (lf 87971467575444)) (node (lf 4899528713) (lf 810743595539005486) (lf 4899528713) (lf 4899528713)) (node (lf 62129722662989) (lf 14497079308) (lf 62129722662989) (lf 62129722662989)) (node (lf 3473693) (lf 1044926379994693644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 7305739396888977145876) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 8855301925681393827856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933397) (lf 9150512901047276126260) (lf 5704933397) (lf 5704933397)) (node (lf 136905641320629) (lf 122610043469874) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 981891930814890000) (lf 9003056034351061729318) (lf 1187857)) (node (lf 101717107859607) (lf 1080963973643681816) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398229021) (lf 927847081589702720) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 14967046252) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 927848737836482614) (lf 972886383511781432) (lf 14429642899)) (node (lf 11658900736126696767540) (lf 9150395794262824747036) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16577798375) (lf 122605479125012) (lf 16577798375) (lf 16577798375)) (node (lf 1056881) (lf 891787497708158984) (lf 1056881) (lf 1056881))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 1098997070428012626) (lf 1826977)) (node (lf 50033081278475) (lf 864786791067549742) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 860288693830090772) (lf 7449927727) (lf 7449927727)) (node (lf 3506479) (lf 97863783038988) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79174032212100) (lf 3244397) (lf 891794097328144404) (lf 79174032212100)) (node (lf 32439284441139) (lf 1116971880478834704) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 7600923349557583544374) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896983) (lf 118760075100216) (lf 7986896983) (lf 7986896983))) (node (node (lf 3422740499) (lf 13086916632) (lf 134148203708458) (lf 3422740499)) (node (lf 35737953558553) (lf 1080969471201902616) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 8855419045659984740416) (lf 138553297944732) (lf 138553297944732)) (node (lf 70926889558109) (lf 801715503818178568) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269787) (lf 107215269232704) (lf 990893080339775544) (lf 1269787)) (node (lf 11806492703664705568800) (lf 7379562406379015110684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161893) (lf 1004403881100640264) (lf 7584161893) (lf 7584161893)) (node (lf 3260675) (lf 909801898767892488) (lf 3260675) (lf 3260675))) (node (node (lf 4362346521) (lf 6420169578360718196752) (lf 1099005860212736104) (lf 4362346521)) (node (lf 51132458688525) (lf 8855364992568851546158) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 105013293449236) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522875) (lf 7248248844) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597587) (lf 3260743) (lf 127550597431308) (lf 1597587)) (node (lf 6912663591) (lf 6715425569931664982032) (lf 6912663591) (lf 6912663591)) (node (lf 16107815112) (lf 7084387492795500675124) (lf 16107815112) (lf 16107815112)) (node (lf 8255332403) (lf 1098983323579875366) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559941) (lf 3506553) (lf 1098959680724369428) (lf 15944059559941)) (node (lf 31339638579221) (lf 837765192095219736) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033349713947) (lf 9298276005921082507318) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710259417144) (lf 134155384815676) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 29139004497941) (lf 1116999920441557020) (lf 990889780730888242) (lf 29139004497941)) (node (lf 1116998273120780468) (lf 117653516222488) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876163) (lf 1080977167783411788) (lf 1876163) (lf 1876163)) (node (lf 1056879) (lf 9002677715489687502856) (lf 1056879) (lf 1056879))) (node (node (lf 18143888187405) (lf 117660831105100) (lf 14496399420) (lf 18143888187405)) (node (lf 127007486189767) (lf 7896134290838605381660) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 122606686879756) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 909808493555515404) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 1098959680723828756) (lf 4764803079)) (node (lf 162734700691464) (lf 9297978747454954586128) (lf 162734700691464) (lf 162734700691464)) (node (lf 12470512451469814947858) (lf 900818887158333492) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 64329148440629) (lf 134153237332010) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3154239495) (lf 107212047581200) (lf 1044926379994873894) (lf 3154239495)) (node (lf 12416622741) (lf 98961684070424) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029675162) (lf 1080966172667183162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136904835801273) (lf 1099000918181838922) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 98966046916740) (lf 878304193998700596) (lf 990889781804892210) (lf 98966046916740)) (node (lf 137451705688218) (lf 783712102170083356) (lf 137451705688218) (lf 137451705688218)) (node (lf 1908965) (lf 1080981565829988436) (lf 1908965) (lf 1908965)) (node (lf 2023615) (lf 972875385174114312) (lf 2023615) (lf 2023615))) (node (node (lf 120956816408724) (lf 131954482479188) (lf 1098987168515063878) (lf 120956816408724)) (node (lf 14564270279) (lf 9150395804158429397038) (lf 14564270279) (lf 14564270279)) (node (lf 13429734148749317144652) (lf 127556167467020) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3408159) (lf 101158828195852) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1140924423) (lf 3473761) (lf 8560117993903508357140) (lf 1140924423)) (node (lf 131403384938639) (lf 900799095949033488) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045589) (lf 1135006070466052148) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461493) (lf 97863783145522) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224988445433233416) (lf 107212852920344) (lf 1098976173398310954) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 900822184887795736) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 1080969471202000960) (lf 6241820701) (lf 6241820701)) (node (lf 16980598971) (lf 1044957723861254236) (lf 16980598971) (lf 16980598971))) (node (node (lf 963870385950048390) (lf 1080971125167358006) (lf 972888582535069752) (lf 963870385950048390)) (node (lf 516155) (lf 819740899189112860) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 122610311200831) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 990866690986704904) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826971) (lf 819734300642705424) (lf 1044950569519480914) (lf 1826971)) (node (lf 120410416439435) (lf 8043645202929371578414) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 122605479100436) (lf 16175194343) (lf 16175194343)) (node (lf 3277107) (lf 909828284765110284) (lf 3277107) (lf 3277107)))) (node (node (node (lf 109960827576454) (lf 3211631) (lf 909808495837659156) (lf 109960827576454)) (node (lf 92487031319406406334308386) (lf 9298239956233342550032) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804116066455) (lf 9298023804341949300790) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 1044957721445335096) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 131954482479128) (lf 1098993765584617514) (lf 5570453523)) (node (lf 66524279136281) (lf 109956800512024) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 9298239982621621616704) (lf 1827023) (lf 1827023)) (node (lf 68727329235005) (lf 909801896485683208) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107127827) (lf 963877535526600768) (lf 1098979471933669432) (lf 6107127827)) (node (lf 1630403) (lf 7896071240443822080028) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 891817738707189768) (lf 7584161865) (lf 7584161865)) (node (lf 3326211) (lf 8560235080896750436360) (lf 3326211) (lf 3326211))) (node (node (lf 532513) (lf 7084252365015470014480) (lf 532513) (lf 532513)) (node (lf 7315496973) (lf 1080959575597416494) (lf 7315496973) (lf 7315496973)) (node (lf 1657395039200723048) (lf 105014500868134) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3350935) (lf 945866977925742604) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155659) (lf 3506497) (lf 1098989367538040844) (lf 155659)) (node (lf 319523) (lf 8855139796094808195088) (lf 319523) (lf 319523)) (node (lf 1504262753983447054) (lf 9150566940944269787182) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 17248952553) (lf 1004403883113906214) (lf 17248952553) (lf 17248952553))) (node (node (lf 2885787659) (lf 3482023) (lf 945837292856688660) (lf 2885787659)) (node (lf 133602945179827) (lf 864776894657298456) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 1080963973643862070) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 122608834625596) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 878301993364799516) (lf 127550597431338) (lf 12013723795)) (node (lf 8120639541) (lf 5637767192) (lf 8120639541) (lf 8120639541)) (node (lf 23623368736) (lf 1117002666804346952) (lf 23623368736) (lf 23623368736)) (node (lf 114852675792886373586534460) (lf 74774038544392) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550643867) (lf 1135014321366990912) (lf 945866977925742652) (lf 12550643867)) (node (lf 1459221259950292996) (lf 900805692481929244) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 136905372803301) (lf 122610043125768) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195149) (lf 118756383490056) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73733) (lf 3162443) (lf 7748380189865518874644) (lf 73733)) (node (lf 100067236438150) (lf 7600869285471334072336) (lf 100067236438150) (lf 100067236438150)) (node (lf 16107765904) (lf 9297996781644673400884) (lf 16107765904) (lf 16107765904)) (node (lf 16443662515) (lf 122607894986794) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 6789203551122010554406) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 95663149137944) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139091) (lf 9150449853951027707962) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456441) (lf 1044943978019749958) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83417800140907063963435012) (lf 900827139535339566) (lf 891810590002561074) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 1080981565829988376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 131948912214092) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 8117315064743311228936) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 136352529055820) (lf 127550597431356) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 1116978477548601372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 105015708942348) (lf 16040943819) (lf 16040943819)) (node (lf 3375385) (lf 1098959680723648524) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 7748434233061047418900) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 9297996761853464100880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 981902380672499858) (lf 963869282075770932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329169461) (lf 122607492366386) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892722831) (lf 878304191582781456) (lf 945847188461338662) (lf 13892722831)) (node (lf 1499191) (lf 1135006070465789976) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 9298239979323086733370) (lf 6241869901) (lf 6241869901)) (node (lf 9445854497302006923448) (lf 1044957723190165586) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1677910023) (lf 981891933230809140) (lf 909828284765143096) (lf 1677910023)) (node (lf 68723570860085) (lf 6715425576528734748700) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 1117024657037197396) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 7453313342881852227592) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 1117010368419266646) (lf 1098997069891141706) (lf 221199)) (node (lf 15638143177) (lf 9150404811357684154414) (lf 15638143177) (lf 15638143177)) (node (lf 7584211051) (lf 134155384815628) (lf 7584211051) (lf 7584211051)) (node (lf 3424553) (lf 828760191729549324) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1677860873) (lf 3195235) (lf 118757188403220) (lf 1677860873)) (node (lf 16174669969) (lf 963849490866470928) (lf 16174669969) (lf 16174669969)) (node (lf 65426781003799) (lf 7084387493895012302902) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980596) (lf 122607895019576) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187977) (lf 102258473984024) (lf 1044936275599491114) (lf 1187977)) (node (lf 9076653868811560468630) (lf 1135009369000722456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 9150512907644345892928) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 127558314983528) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 107214866645050) (lf 8560235107285029503032) (lf 31337759285257)) (node (lf 1564855) (lf 7084387479601361141788) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 1004384089891045384) (lf 1908841) (lf 1908841)) (node (lf 1157563659344281792) (lf 972886380290555912) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8191210140627507527822) (lf 927820693310210064) (lf 1098999269853921372) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 900815588623450158) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 1004418175557320724) (lf 16040911055) (lf 16040911055)) (node (lf 3424567) (lf 101162317971468) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 120960775323660) (lf 1204357)) (node (lf 1876149) (lf 7379481334988652527632) (lf 1876149) (lf 1876149)) (node (lf 16040714439) (lf 6863008549512073887796) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 1004413778718703654) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 3277173) (lf 118757188796436) (lf 5033517067)) (node (lf 837769598330101906) (lf 85767544340504) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16644776150) (lf 1080963973643927606) (lf 16644776150) (lf 16644776150)) (node (lf 66528440393833) (lf 14967046204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 900827138327379996) (lf 7748461271151486107698) (lf 14161436819)) (node (lf 66524816023577) (lf 136347495530520) (lf 66524816023577) (lf 66524816023577)) (node (lf 843811) (lf 1080973869248577608) (lf 843811) (lf 843811)) (node (lf 140754468946164) (lf 666607515668217864) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12550627467) (lf 1080973874818842696) (lf 1098989367538040892) (lf 12550627467)) (node (lf 47834058006599) (lf 927827290380402716) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465828) (lf 105012488142856) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 1044909887589253128) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 801722100888190996) (lf 10000343173)) (node (lf 1035927981531652230) (lf 9297969740255699828752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 63228026200147) (lf 864790090139303988) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315699) (lf 122609103093802) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 3359103) (lf 828753594928267302) (lf 1171471)) (node (lf 11363464596172608782356) (lf 1116988373152940056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003542139035) (lf 9298059835337991585850) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283577) (lf 1099000917913403462) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980840616371454885892) (lf 963877534318641198) (lf 972892980178993202) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 1135026961187029016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 1080981565829988428) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 828737101985300488) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 981897981551394894) (lf 1044953874094161990) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 9298239962830412316700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722712141) (lf 122608834625548) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375389) (lf 909818389160312844) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 801722104780570644) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 864770298930003984) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6241820755) (lf 1135006070465986612) (lf 6241820755) (lf 6241820755)) (node (lf 112434676543674628493180980) (lf 945860937054306354) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706439) (lf 107212048007184) (lf 118758396756006) (lf 13892706439)) (node (lf 101717107957927) (lf 100060658843672) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 8855337980866691924032) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 122610312216668) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659603) (lf 878307492667850806) (lf 1044936275599523896) (lf 5838659603)) (node (lf 68723839311901) (lf 810733699934355484) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798663) (lf 9298239994716249522262) (lf 7986798663) (lf 7986798663)) (node (lf 8658034801) (lf 8560117987306438590472) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319063) (lf 1135026965952036954) (lf 1098989367538319434) (lf 1319063)) (node (lf 1663051) (lf 837765193840148526) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 122605478952980) (lf 7449960527) (lf 7449960527)) (node (lf 3326251) (lf 118759201587212) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 1098959680723976212) (lf 79791760533807327459983364)) (node (lf 16174817425) (lf 8855364976076177129488) (lf 16174817425) (lf 16174817425)) (node (lf 1540295949585793046) (lf 9297996782744185028662) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8121147495) (lf 945860937456959544) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 109964249595928) (lf 14496006186) (lf 1812111379)) (node (lf 31339772813337) (lf 105558753935384) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832844956) (lf 1080969471202066496) (lf 14832844956) (lf 14832844956)) (node (lf 68727732084797) (lf 666607512983797768) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330428896601853558792) (lf 1135014320964337722) (lf 1044953873154637880) (lf 10330428896601853558792)) (node (lf 11806492703664705601592) (lf 8855274910680699322396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121032807) (lf 860285394489851912) (lf 8121032807) (lf 8121032807)) (node (lf 3219847) (lf 7748542312855034740744) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 1080943082922508304) (lf 1044956067077619804) (lf 4362346525)) (node (lf 7315497035) (lf 1116988373153185838) (lf 7315497035) (lf 7315497035)) (node (lf 1974385) (lf 1004423673115541524) (lf 1974385) (lf 1974385)) (node (lf 3391803) (lf 14496006156) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1044956066809085964) (lf 1597575)) (node (lf 1368103) (lf 8855220860888101011472) (lf 1368103) (lf 1368103)) (node (lf 13893181585) (lf 8855256909476329340980) (lf 13893181585) (lf 13893181585)) (node (lf 7852679219) (lf 1044940128051331110) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559947) (lf 3375481) (lf 9003001981259928535060) (lf 15944059559947)) (node (lf 1089973376620322962) (lf 1134992876326060056) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398278219) (lf 9150548930943806783542) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 7248273468) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29138736029715) (lf 963877533110681628) (lf 9002839868166017318962) (lf 29138736029715)) (node (lf 136902151184567) (lf 1080977167783411736) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 9298239987019668127816) (lf 1892581) (lf 1892581)) (node (lf 140754468896988) (lf 8117233999950018412552) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1286173) (lf 5637767203) (lf 1098993765584617532) (lf 1286173)) (node (lf 12027736546106405347334) (lf 1116978477548535836) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117024664621449416) (lf 105013292728332) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457297) (lf 801722100888010764) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 118757188255764) (lf 1006706695)) (node (lf 7046897673) (lf 819734302656217104) (lf 7046897673) (lf 7046897673)) (node (lf 63227757748243) (lf 9150449850652492824628) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867123) (lf 122610311200810) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 3506559) (lf 9002839861568947552294) (lf 5301739535)) (node (lf 12148170901) (lf 864790088797028376) (lf 12148170901) (lf 12148170901)) (node (lf 138003407790235) (lf 1080966172667117626) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956185305) (lf 1044946177043005514) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 810733704834072708) (lf 1116999921649516590) (lf 1044953872751984690) (lf 810733704834072708)) (node (lf 104466155454618) (lf 6641611578635998052380) (lf 104466155454618) (lf 104466155454618)) (node (lf 893029) (lf 1135043453861691468) (lf 893029) (lf 893029)) (node (lf 2056383) (lf 1098953083654062088) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084564) (lf 117660831105108) (lf 990900776921169990) (lf 990879889489084564)) (node (lf 57729259986953) (lf 7600869301964008489006) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 14967046156) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490077) (lf 91266713174028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7748461254658811691028) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 9150449830861283524624) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 981883680853753908) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 1004423675128807474) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9346855575561) (lf 1080943082922598416) (lf 97860561813546) (lf 9346855575561)) (node (lf 135802102669479) (lf 1116992771199516696) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 105558754033728) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 134154915668084) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 107214598209590) (lf 8560181064089500958776) (lf 12282159239)) (node (lf 11658900734477227950108) (lf 9297969746852769595420) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638257863) (lf 122606687084582) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 909801896486076424) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 702640708586242064) (lf 8560280157574954451026) (lf 1269911)) (node (lf 12175328513094859710474) (lf 7600923345159537033262) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7449731119) (lf 1004403881905946644) (lf 7449731119) (lf 7449731119)) (node (lf 3522863) (lf 1098976173398310924) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900799099506311300) (lf 3260781) (lf 9002902902068126203924) (lf 900799099506311300)) (node (lf 63225878454323) (lf 1134986279256752144) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804250415303) (lf 864791189650931766) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 122610043519032) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 117660831105048) (lf 1098987168514752554) (lf 5570224147)) (node (lf 66524816023607) (lf 1116998268757737496) (lf 66524816023607) (lf 66524816023607)) (node (lf 16913244316) (lf 9150566950839874437184) (lf 16913244316) (lf 16913244316)) (node (lf 70926889558077) (lf 828737101985054728) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959660571) (lf 927848738507571264) (lf 9003002001051137835064) (lf 3959660571)) (node (lf 12953526433) (lf 864776895462899740) (lf 12953526433) (lf 12953526433)) (node (lf 8121032805) (lf 74771019038728) (lf 8121032805) (lf 8121032805)) (node (lf 3285391) (lf 9002920909869565952008) (lf 3285391) (lf 3285391))) (node (node (lf 270361) (lf 6641530507245635469328) (lf 270361) (lf 270361)) (node (lf 59928551710733) (lf 9150512897748741242926) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 122605479493652) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178813) (lf 134148203708428) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 873778601320824964) (lf 3293511) (lf 1099005860212703244) (lf 873778601320824964)) (node (lf 56628003266567) (lf 6862999522521609830416) (lf 56628003266567) (lf 56628003266567)) (node (lf 13826064528) (lf 7379535397975390371892) (lf 13826064528) (lf 13826064528)) (node (lf 7718199347) (lf 1099000915765919782) (lf 7718199347) (lf 7718199347))) (node (node (lf 42332338626565) (lf 3539321) (lf 828753594659717158) (lf 42332338626565)) (node (lf 64325255864371) (lf 864786790262095896) (lf 64325255864371) (lf 64325255864371)) (node (lf 12765696388745191374922) (lf 7379562422871689527354) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 13872528070710125199416) (lf 1004413780866187334) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46731190542357) (lf 1135014318951071772) (lf 1044932977064640562) (lf 46731190542357)) (node (lf 136351858475188) (lf 119852807913496) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925351) (lf 1117005965339246668) (lf 1925351) (lf 1925351)) (node (lf 1007735) (lf 6789149491433807593480) (lf 1007735) (lf 1007735))) (node (node (lf 33537319477269) (lf 119852807847971) (lf 134154915053628) (lf 33537319477269)) (node (lf 127008023060679) (lf 9298086840443081441308) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 12818137100) (lf 7315742763) (lf 7315742763)) (node (lf 3227925) (lf 945837291111350284) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 6789203541226405904404) (lf 2617368583)) (node (lf 58827831894059) (lf 7084387473004291375120) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512453668838203410) (lf 8855337974269622157364) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727597867093) (lf 134155384815658) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723143) (lf 878287698908119056) (lf 91266713354278) (lf 5301723143)) (node (lf 16443187381) (lf 963869282075574296) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029609626) (lf 1116994970223018042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360920) (lf 118761350226002) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 810733704834072708) (lf 864790088797028387) (lf 1044932977333436466) (lf 810733704834072708)) (node (lf 35738222026805) (lf 783712102706954268) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 1117010363385823316) (lf 2007269) (lf 2007269)) (node (lf 1958111) (lf 801715507710803976) (lf 1958111) (lf 1958111))) (node (node (lf 120957017759892) (lf 136352529055828) (lf 8117513259410799607882) (lf 120957017759892)) (node (lf 15638012103) (lf 9297969756748374245422) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314408012) (lf 127558314950668) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3440927) (lf 4026875916) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1677795335) (lf 3490145) (lf 828743702544842772) (lf 1677795335)) (node (lf 1071961176664227982) (lf 8855337954478412857360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433429) (lf 9150566944242804670516) (lf 7852433429) (lf 7852433429)) (node (lf 1135043461982863588) (lf 122607492759602) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784716) (lf 95660598911000) (lf 101159096746026) (lf 1224996691971784716)) (node (lf 7010591510958326464662) (lf 102259682131992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 1116998268757835840) (lf 8389369933) (lf 8389369933)) (node (lf 16846315739) (lf 122610311331932) (lf 16846315739) (lf 16846315739))) (node (node (lf 13745439023113) (lf 1135014320695902262) (lf 8117477220718175928376) (lf 13745439023113)) (node (lf 516151) (lf 819740899725983772) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 127558314950719) (lf 16577781959) (lf 16577781959)) (node (lf 17249050817) (lf 1044909887320457224) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 837748699420622864) (lf 9003056058540317540434) (lf 1237135)) (node (lf 129206509461643) (lf 8855301942174068244526) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 1004411578487455764) (lf 16175194319) (lf 16175194319)) (node (lf 3309875) (lf 945857082320945164) (lf 3309875) (lf 3309875)))) (node (node (node (lf 109960827576452) (lf 3285391) (lf 9002920916466635718676) (lf 109960827576452)) (node (lf 92487031301390908245950482) (lf 783712100156669976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 900819986133090358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 105015709368376) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 136352529055768) (lf 127557845188650) (lf 10134659219)) (node (lf 4362543157) (lf 1080973869248479256) (lf 4362543157) (lf 4362543157)) (node (lf 23623368796) (lf 9298276011418640646208) (lf 23623368796) (lf 23623368796)) (node (lf 68726792364093) (lf 945830694041518088) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107127819) (lf 981891934036115520) (lf 118760543928380) (lf 6107127819)) (node (lf 1663171) (lf 8043645193033766928412) (lf 1663171) (lf 1663171)) (node (lf 8121032777) (lf 1004411577682149384) (lf 8121032777) (lf 8121032777)) (node (lf 3482023) (lf 945830695786921992) (lf 3482023) (lf 3482023))) (node (node (lf 10805813393) (lf 7379400270195359711248) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 1116988373153251374) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200706664) (lf 122606686912550) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3375425) (lf 118760812396556) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p36768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14aa96ac209010e091a969c3cd081e0eba8d7c3b9076a46ba80ccfe102ce3e8260ccc1925a60fbc80c52d387da3062802c3b90a660e22800c40b07d5306680283f920010bae17592d325aa30441878c18a5ab0bd417e8c36a5a70bac5628ab305ee2ada968c033026d4b3e39887270d8d4b363a48702a44b169491292c6a59700ac96252c986ca188c3138338a58f08240478246a58b14dc1c552c387fa14dc2cf8209010e00ac12387c90715205642a8814a58314fc33047a390aa1e8a95fc6090c061d0a95ec3110c994aee1fd81a524a61dac95cc8170f4b1ff43d252b787f20fec78346e98a3e1484374520b8ac6482a95ac12503594ace39b87330e62088c17381df04bd4ac63af8712a55f1d5428252ad85864a6a955c5350df61702954c7d90f394a9e939875b0e854a961be84fd09f60eba951c6a70d721d0a950c25f012203441f3529f811e09123ecc8a10fb14a7615e929b8066085294cc10f08990b2e1af82ca9a0f0d6c6835297804e0e1a94ac05504b208aa949c189030a0f92948c4fb2426007c0c181e6a51f22c43e8528b8a0a06ac943c859250b22a43d849a58ce62692941d237105d49ce36c86d70a5549be1b1837aa4d314ec359858ea4cf071c06f525f8db613ac389525d82f2128a92dc5cd0bf949562e6821904a948ee2758714a2bb07f468385051ce7201c42fc86110bd341e0fe8374934b0d7c10c85cd04aa072416648758daa060419748278bb61d0a40cc4f906ca1b9c3a147838c62043c14941bf8c4214ac33e8664837b06f40e681be8ee7145494385c08ed70a9422f86c981e204ba309c30b05f231ca2a8c55100860e622dcc8a30f05084e934925f24aa3d2c013881922ba45c41f7859d077214b41c388110ee621d42dc857b24aa3d2c013881922ba45c41f7859d077214b41c3880d0ed6209c109808107ae100c1ec84950032004c41c85670a7e1b148b9851d0a36145c68383cd075e48ec29692551e96009c40c915d077245c42ce83ef070e20343b5882701020f6424a80190a7e45cc28e851b24b5084e92a8f4b0772009c40c915d0a5a45c41f7838710221dcc43a880d0ed621942ce85670a7e1b148b9851d0a36145c73a8e771ce608d4859926724ba16e42bd85f1134a341c69b9285079a18443098617250601549059111003e084c364822b05b60a5412c924b8dba1d0a364c7450ebe337c39281fd0a0e492c45746c58d921ca43625267a4aa3d2c1dc802710324574296917107de0e1c408877310ea167429f91730ada49742dc525fa2e214fc92e91728e1b1d743865257832e04da8b6c83f11621e9a40cc53f22e645b492a8f4b0772495c406876b1032147428c9272a4af14b428e851907121164229926f07d145b692a8f4b0a7e45cc29680191fc2008c1dc925f24ae0e24945926722d9497e8b888110ee621d4872853f22e649d42cf925ea51b1be41ff85c0a4bf14b492f528b87f63f82933c51d0a36114c933523b8896118c28d8e7722c6493c229843d01fa03cc888923b20b14a2628a928790e6228443252858b3a1452941c6150c2e458c0879110a50316742de527f8b3e16f292ad25524fb00c4930c0e700e9495692a90e522e2012c8aa83b30a7e45cc296859f1fc20ff4930527b870e170493cc81124ef225443a52638df6193a3e4d2630f9149d61fe8fe0a4e70f9c201840922aa151c938c03d072d49be8b684a522c51dde3bb888f0c9d49b6345815b05c549ae0738078a4d314f48b75267a2c612942255265904e498e450880ca4c30e1c408877310ea497e2e0925d8df6452a92dc6150896458a92cc013001a01e292bc38724ab00ac7f052538a7200b422f838aa4a3115c079812ea49f1a2c0ad8482a49b07c40e585030f76492e4588856a4931c0c07088a711521e4a3d0c87f0f41491e41388a10f09491635086ab0e8505060a5867102e21a7409dc7ad10c2227203fc141001e04ea03ec07f001601f2921c55924830b542e1c051045916fe2e1850b0b7d48fe080813687e716741f985c0a47b1b9419c4005800a000c91e4101820203fc0f3471789fa17ac20947158e2a1c9c38b523d8c2e09fa40fc855103d48ee15b8292a44348843e452398e4a17f445792379162220291ac8a1104d48ce3b58818a463040c09e522f91421f22916c0050002167c122483b8eee20ea438c547072d1dbe3b78870a457041409c5229803204e23eec7770fb9206e3b7881aa44f0efc2c8522587ae1dec3e652238b82209c910c8a110e5487e2e085bd243b1d242fe48298c1616423bdc77b10511f2e44a87caa437041409f521983ee019c282921781c6485642e8797910e1e5a909c15502b2007a908c15702a6007a907c6db031212f2906c0b501c1482e02a822c8f031fb445888a486e70d6c1b9477f8b9a1d5405a81fb0a0a215c42e87810efe21243cb88850946037c1fb85fa8cd3040c14946638cd2146c33142eb85d6482c18482f11595482e1758c7b05de2bda175c30305d60c0456b52098c4e0a4a903c1cf03ae06ea8afc3fb07e2457a902c18503120fa28b0c3f107fa4582901c72f0e5a06c40d981e6a40307440ec81baa3ff1164227916a9fe33fc47fa83fb23453fc61fe83f91fe147f61d983b91ecd47ee3978727030e0cea8fcc72f0e5a013402881e6a3ef47dc80983fb23c947de1fe83f9201d) (ReplayFast.packedGroup 6 0x31845de93998afa496a9cbc5d704a94e56070879b0bf94e4e36784a0a723140c9c7c705271b21fc42c538ba6fe4e2690a80e0a70f20543df53858f9e1f029c1c033270314f410a5325829605b2988c18918bd4c3e3be8856a5bb011402381e6a5971de43df5267a4ce06ba90bd21726fd4aee0e5886ca543037c2fd879b8f36222a94fc01300e94a3629c935ea5170e6c2425225816e03828aec74b200b138c2815001910a17ea63dc10f0c620a524d2c00b002a04fa45cc7030a6a1c1212ec36904b922de1bf9310916b0dfc800477f898e1dfa420c671108122ce0f8928a91630dfc95048af85f62692454c7510a05229e29a928c91470d6c8ae48a187fa4b2a44dc0272009209e36c8826912b023c912488fa64a4c3a443c36125b90ce61b4833890c34c9c63d4855805a4aea428c5a5253d1dae016876a86eb0d6c1ba425386c2094a121c2090485091e1048246848b0824122480b83f24832166c35f059909561b08254849f0d84127425186c20942120c20904810a06105828084fb082c13e437186b60dc21b7c35b06dd0db61ad836c8f77202c3dd4809901620223fac80b0fe91fae40587ea8faf202c3eb479b90161e6a0e5c86103951ede43087b6906b218441a47fd90c221423ccc8610f311eb643087ac80131ff400447fb8ffa1fea3c7c7fd0f1d1f863fe87e08ef321543bc478d90aa1e32442c887110920ce4438832904b221c412483d913620f2421c89b1085208e44d882290ff22a4453484b9152212a416c8a910591fbe45487ee90d322c4434477d91621df2424c8b1109120fe458883e905f22c441747ed91621fb23f2c8b10fc921f643f888e8f1322543c445d9914617623e1c8a10f851da645087689073228441c472591721c92437c8b30e4921b645b872490d722d43924869915e1c922ecc87d0bb11456435851490cf21a428a486590ce14523e1c8650a291f0643785148f7f21b428a41cb8f82072a3ddc7c303951ec63df81ca8efb1eec0e540098efa00223bcc77900111dd63ba80088ee31dc4004476d8eda00223b4c769001114160f8850510b222a43d88177035a229c368870310ae22c43f682a5065d0cce1ae8332865f0d74197433186ba0cc29a5c1fd26954ce61b2933886f70d8c1bd52e986ca4ba2981c38126054dfe0fd92aea6fb1d6468352c78b4a4b1a949c37f25254a66318929890eb0d7443a523d86ca48f2907c4eb241d097e1b4825e882713f420944b989f212e21f5c37f07d50f961bf83e487c70dfc1f142e186ce0b82172c36705c90b9e1b382e6888b0e04222537b86ca0ce219bc365066d11361c0844c888f0e0422343ad86fa0eb2243c4fb090d121627d8484890713ec24142df86ce0b7a171c36705c50ebe1be83ae87570df41d543a786fa0e9a1d4c37d07510f9e1bf83e687d30dfc1f4444b8702112a23fc4fb08fd120627d8480898313e426044bd89f212f225dc4f9097512fe27c84bea40b0dfc90240cd86fa0332978c38125e14ab629f92aca49f13ec927526d86ce49b29bcc02f25f604da9bbc0f104fe4aa4097537582da4dce42d87a991361ea29b8d20b045a15641e652958ac64a523dec7bd03954dbe26d933ea6db00b41c4536b805a03cc9b4d305025d4d9e29d858f0a4219823e3c89b0f8d211643088448fcf226c3f35365830e06d29b1c2270452002c9b0c51704294d7e326935d87124d6e40a8890a6b303c498e531783463eda813d027262d4d5e94787c4a6ab06d40c484eca6a71e8c44853518ac21564360534f809201541e6425d8e8609740f340cd80aa158c1d740c9819a032400f534d8a46005c115534b8eb2140a9a3c341268d31c6229845f21012b36638830b15994d2636d84eb0e2131c657482f918e111261c08448a04f114c22f9026a68f137499f534582ee06b2420c751267a10ac424884b116222a442b88410a064d0e0e0846ca683137499481f110c606b43dcc80b0f714cfe0fe930ca67b060436a933b8856128299cc6dd06714cde27d848aa66b15642c95333a05242e40d18fb2a6633d6c78081a31e294cbe846845b23c54cb62ee85db0a554cae42d889991362262994c1f109ba140a993c31105f60c34565532586220c344765321a6424c940d381a91ddd4c9678b81a31e054c8e2ac858ea6433c3c77c81a51eb94c7e1f783fd200d476e84b845523b54c76016812d260b4ae41c444498c62112263dcc7b26094c6e0c281b4a6331d743875317a05a115486453159bf611547665197a0de11548cb4449821e112247fc8ff00ce236a989cb0100ce2982988c3cd08120eba987c985061623fa986c7590a0639cc1b9530b930a0d044b653098a46005c116433b86ca0cea983c031009201d23e7c7fd0f9d31ee18582f918f54c1656b82f315ed4c0e082844aa603004400b8074a5ff4bbc97952fd805e04e497dc01500e94be627d848ea5ef0a5c00f92f5831e0cf2979c04904594bc627c84fb08894bbe2b0855d0e8509fe105827e997f2e9c65f834119e14bb61c0810508914bae22a9190a5d31b7419d52e799be2e5c1a08cb8a5cb167c1048772904f1d74413437b8ebe0dea971c38108912b3656682f315d14b860158fb8a5bf15641145237816a0d7c2e6875524aa17f43e8d2370fa14b7605a8254867b0d9419e52db86ca1b7419e52d9830e06ea96bc5e90bca)) (q (ReplayFast.packedGroup 6 0xd8c073860b04e1531e3129302a98b0bcc17c8ab6a9870d9c1b1831a9c2f38741b383630066085429e8e172982228c18e86931c09530639783670e7a0d8c18d86c0a97f52d4700836706c652f470e829f297552f6a5a8e0106ce0d8c9568dc9053a52ee18d8e04a97300c4a5bc53f042952d61b2836705220a3c28d94b3801e0852a58c36706d252be0248226a95b17342fd54ab86ba1b4443453e38eae07e49f1462b8c5e18aa382c6d10e095116a2283cca8330304a0c545b83f602dca2d8506a95307dc0b687a910b6141aa53c1930dce12f2a27c74b289d030e06180c5003d4f069e08374a94b05dc368832ea9471a2417354a18e961324281549f8eb25272620c1fb188152760fd8506a93719e40a882cca933052c338846c915b0d2445645f590b6217444c88850d3a1c8c2fa54978212007a3f5c7eb10c55256908801f050a0b8aa49c273066552462e585faa9030bf4a40548f85fa052433982cca7bb225c0bb83490da24f72a46c1a703523e82a45c6712906227442f88452686141a9d1c57b274552260ad8486a90f1b3c9c8548583ee05c2a41c6710d3152060a49472a8ff060c0da51c998320fc41fe91c88213043408481e6a38b47141f89012a8fb15f41dd547ba8f6137c2718a8aa8f72c442708a96a8f34dcc0b4547787961652a3ac4df09c213645d44c858292052c64254738ea24ff60fb93fca8e30d940c381e6a8df061c19e53dd8fda0cc28aec6d527b940060c392e8986f13a42db874903e2457480093908b2f07b43a480a1186d16562ca85170b2d50363a481fb09b6507a933c5cd016a1ebc3da928f0f2e2214a0647b783da1e643db9266a8d70284a35546d83da1d5426e941ea8d707b48ae9469a42a037aa33c1fb28cb4fcc070530f82964c3c28347b18f621ea40b45463838a0cc2a30c11d03d606b2a2fc1f122b951763d687e8a887510c0d6545b880a5166419885ca8af09d443a545584ea0cbaa25c1512895514e081828ea8a3056c242544f8a0651369c68702a8970d7433c827505961fac3925449816e02d45fb53918e964e42a23c38106fe12ea41bc7bb106d511602c80e0a8871edc3f95441842e221a456c1770da222b40d7543f8f521ec23dec7bd0359400642e8721200150ee01d943aa87b08dc2fe543b8a924b2a282c4e30a0950e63d187cca43f1e143c687c310f2172490f854510d150de05394358f1e205aa19d3ed06e950c68cf845f20cd50be96e8074a85b4e34281542b8f52200c1ba53d983e2047c9ec9328a85314642928664a84f210c42d54098a7619920d5c11f03554e6e4258858a6234f049be52a183e6318603380e0989b0dcc0d787b7100d310605b80de986f16dc9504a2d907e215c28348a3945a09b44514bbd8a7a164a3eec147028a09fc3ee8774958b05dca0448a3958a228a5aac5cd24aa1f442fd48a3989a31843aa8a2d284e30dc6208b5503fe4c4428188a310ae21749478885177a28b262ac183030a007a620d427186e1d5451684e10a06228c42b885d251e22145dec263177a17349cd925b0466310412a841701823152a13c26914594c4626184c726212b160fb8ac4a8130d24a045413831206ea9fbc21705c94f6e425883098bf4fdc0704c5b830e4b6a516cc5b145a07eca09826b04ca30dc5de8759016a313462f85031146215c42e928f0f2e038403582311882221c20a93daa807141c9ecd37302e5316e63087552806098461b8c4d27b2316c451477f83021b543bf54258e521cc438954238b8250863c7887aa8072ef46308755145a07eca07940326fd507ea07937e98cb041409e4c5f89be131c6328c5f0eba497aa0ec6830e85506e1e894198bae1012315c62b0e85094e2eb8252a82f00ac05554158dca0cf2988d31103754a8605a85cd25414f461a793d0a82728b45aa8c4d014207b4270941518c209ac61b87590a0621741329412a82b0284270875524322b12a09cbbd0f2e504a45cc3491171504e05a80dea8231d2c281540f90ba22143cb8857251e02d42e6940da4b6221c11a80e0a7cf0d3c9f3540b82ee50263688330a80f0dcc382887f10012096412885ca80b01a4070540398b63132a00d3a90bf54ffe0fd806927fb141c9fdd37302e14fe60b893f78f521e529fac06901c64fce90a8506a7e34a3c3c853ef8daa0f44251437186e24fb69d38170a7d7484417253e98182101a9f3c1ef09c64c329f2c6e7098122e6368817706ba138c3a581f110ae21643f6928510fe0cc419781ad035e1c1438188b9010e167c30b80f1014216f4439922f0fb21f0c122827f0cee175443453b58b964ed29f1c3732782037a9f0c88b0bf51ef694287bc915b1c143dcc7b911594f7e0c086d506614f760c084a2a7b7175c62a53d986162b129ebc04904554f562ac822aa7a7052c0b853d18e9a0dca9e7c189097d4f362e58404a797158c1d653c982f2135c9e3c6cf094517fe08f81ac8bf317fc38e85f8a78b07bc9e1c75706e54f063cc880698b7136462d53bf83fa1d641b993bd900e4eee42f8506a77300c410a53b790be1f529dac0b708094ece3cb80e0a76322142fe5287835e4a1c281488b9012222a9d7c76910194eb60189380a7570c2c1b653a9a73e141a9d3c7ad100d4cee0bc86cf26754e962be93a38b9617f29d0c503273f217c444539d81ce01f29cdc26d04c6) (q (ReplayFast.packedGroup 6 0x100ca8b552981120fdc053552789da062427b552589da13dca91c1890981548630687432a3f124c33f848caa3b1d6c249551781121674a8b52718a8e0edc93843d78b3a0f5a726c2ad1c9a068c44887a324a1546e167822caa331b74387551787ee0f5aa8ac2cf0525544e2db8d0eaa231e94096550f87fa0e1aa86c65d0e1d52263459488aa17004c1f35223811216741fb922307ad54260c78336aa0f129498154df90fa514e140876b0692193a6b0d4c91ac131360f78c4ca70b22643d9526381fa187c21f4ee1a9c621b276dc3ef0b3a1702765c00705013b1635a86649d771ad43314eb79012227a661ccc309962dca756c2810fc21f023fcc81f0ff13a9e44f880906e939be3a98374807f081c045803f001131a628c85250cbd2d765ae8c73068231a2736c3c900f936e61a48ca29b631da43ce4d97a96a39b46e08e691d0239bc7008d970e5e1cdc38782991b6203cc30a845f005a074c0ed8dab036a3934446889110721e8c21f9251092a069c2798db89d3708cc13c4e7982ce39e2734c36506ce39a2740c36506ce0adca294e7987724c72737c5391cdb0d941b38dc51cd3189c15c82909ccb148428d85929cc30e2c93c85bc9c9f167c2e08349258d393622b861524c5390613685909c43114c3264df9809601da6f6c36906c609c26f2c59f114d376e24b83d887e702ac26b83f29ba3167c71c4dcda99e1f343c694d09afb0d9c1b183209adf068ca684b598c4a4b8a5abc6f907e509e65ac94dd16b235f413c95092962537c1b38369044e08a49b194f1006a004c00a85170a3e14842a08b571ae635bc40d929d2a0e35946c9802d1b992d5e1b483670452147c11380130a82148400a803529e24d8c6be82792a1252c4a6f881b004e37447208dcd16ae144430f8de51cd238947378e65064e376c41087cf25aa369a6f2c36906ce08a411385410a42005401a94df2a0e3ab471e8e9b1d960c9c6ed88210f9e4b546e24ddb8732375623192e296af082c1b483670452147c113801326c60a642a0803529be37541c4880d24661f643e18ddb2a0e37e471e8e9b01e22d5a6edce691c4a0e5c2d2840307ce39b26eac20b06d20d9c11482270a82148400a803529be376c7348e251baa116c22a8e791cde4b8c22584a508c639b41cc85a51bc3207c3df4ddb84160da41b38229044e150429080152a0e37e471e8e9b08b611541938ee11d96388422584a51d753736720820b05320d9c1b186171c9a0c84346935f08be11642298ddb1bda379422584a51bc237341938e209c9b18d41624e4184160a6415e92ad1cd238947408e650c2e0c9c7108e6d07ce0fa42018871104248cc3f0880d05020e2407e84591cde129473c481d8eee2072710c5a5270a4b1a6e8c02729be52c413c881b06d20d9c114851f044e004c2a085210a2e005401a94f11afa54247248e411c424a74a8382091ba2398422f8389101a48cc1cb83990806118c1f38e4d0b4a023c3e18769086e393a6bec2792a1252c4a6f94f11afa08dc6b74d7d903608dc6b58d610056363c6bc83fd299e21963e4838690370ecc1dc8d7c84f33b94a848e390412537c75394b11b160ed401e802706ce0da42cf8227045253c4009851f0a82396413c8eb707ce0fa420183972466206c4068865070e187c1fc8ec5094a3b6aa84c5330a6e3b92a83c36706d20afc9b1550595b60bcc564550381fa1da2a80c14b290653fe09d816ca9fb0bcc64854fb90fa1932a7cc4a508894d6622f9358a9ef00ac1c3943529a153d600594f3802a04f2a78c36506ce0da41138015052e53be290822884f7021c05342798b3e082c1b2836707de023c1c3880d0f861da413d827918d153b62cf87c2a9d70d9c1b18860a9d316941eb54e785320c6aa72c51f07cd4eee9dd87e8a9c703040e5476d90361db2a70c9dd05ee2782727d2e31c9d537e1b383690ac6015411754dd86ce0da496f54db8b161afaa6cc34315b9535e32d8492a9a7022405552bd88e2123270ec341069e330270cc7ad02d9382625284ee9c0b189432f4e0186ca0d9c6fec10f0c620a5a6e4c4a509e9220667d82fd18f11f5e44085fc8e4b1f5c3924d9b8c2e03c46cd827f0fbe1f643d1888d257a04b26cdc2f905f6303e09693530c992d66a698dc91b36303c39b83650e5e074c0ed8e191c1206d46fe81a329ae2d6470282bf056238743878e010df60c9c5b954d79c123864607873706ca1cbc1b18b67064e380415c8e1d0e1e1bec5c24b5985e63824607873706ca1cbc1b38b59064e0d0c7008b6529ab0ae438754d3981e1cdc1b2872f06ce0d8c16182bd056e38747028e011c1238643878dfd0df60c9c63782f3195131f663e82f915f1309e1a08c26a9a3021c05554cf864e53162cf92d496af0c9c1404b4996962d241a18b56a9830edc2a394bf807a0e62a5ec47125d952ee23883c30aae0eb270bc61f01fa10f205cc0b904a9303ea5f836506ce52d47008e17297a303c70483271bf9385ea5a8e01299e52fc1b383631c3a385c6e494c5005a117ca608c110c2e09fc3ef87d90f462234096864d061e52eaa60d4b5054a380270bce1d06ca0d9c1b194530066385c7008215053e14f470294c10639533e29b8e18a97f0d9c1b1831b297d533630b864ca98b0d941b380eb01e20a3c70054bfa97e0d8ca628e04a9970bcc61754c986d2) (ReplayFast.packedGroup 6 0xfc4cf95530a6600ac1fd80f703423ac475e844f0c2a0e2c40682af0f86082471742af89f613f42a485471c1e033474f41a187f600ac01f85332aa602241578ecd0342116444d880d102e204491a878f24ee0f641f98ec8855f0fec015844f1bb649941c541a1aaa6361409bc3c9273903deaa980f71d62167476440fb8f4e05c207bc511086a0e444cf83fb005600fc299844f0716203440b923310721e3c1578d5b1d7a04dc6c083b90da610fc00380f701f61bd42e781a10fc6035c05347e3906e10120d0c3fb0056068406c80a48deb13e427e92710dea342a369c3fb005614cc227838b101a48cc27d84fd0da649c474f80cd046a383a369cd5b0da51bd61de8e9e8da7173c36983fb005614cc227838b102621f428884c90c921a3c348886910da215c37a81c30a0d04de1c882af1d7a10d44cf83fb005600fc299844f0716204c43e851109f604dc26487e30c911bd641a8404887750fc0b543c589f613f41e2413780b20fec0158533089e0e2c409887d102e1e3c406883909f213f421d843f000e03ac0a78137162a07dc0b583c90f4e1ea4685883f10b60ecc283871b08dd0abe1c8859d055e3bb209bc4fb00b200bc3f186490c9a1bd414c8137032e02945abc0b728cd0abe2888435133e113c1fd802b007e14cc1c5880d1072125c21f80eb102621f40ea81dd055e00bc686864d05322d5a686c4fb0fc71a341e48490855f10d4227803f092e169427c82af1ada0ee468642af872210d4227851107f600ac01f85330716203441c8497087610fc0a780891cb6204c43e88170f1e1cb439d84f9076234bc9af86490dfa1bd46ae86c105d22c7c15781f71c321f8a6aec4f9165a138c18293fd00ce0292697c03f0d26144424b843f01d6396c0ea81dd1a5e06ec9684d2f856e0af47214b57837604da4cfc391086a00fc299802b133e55dc40892771db23acc5ab8ed49a5b13ec27e8e13019a3a8a4cfc4591db1266e27d84fd1c3e0334757499782060a5221ac39108691dee27d83b1092110d60158eb501123b8c01f8edf07ee3b3caa98ec30a6213ec27c8eeb1b12114c1dc92971a4634944cb8435101915ae27d84fd0a92151c24dce15019a3a921c8c03f1da23b1c1c84435886a1da42168ea5007a3b3c7758d88885b00d427d84fd019a0ea470a83c1007636221c8c3f1005600fc299954b1d86022427d84f909fa10b46918d251a36265c1c58433086a0f4c40687690f8600d41c88dbe885b0fc4015803f0a66552c761808909f63b3c76f859d085a126c215842f0862266c2b58d2f0b7a21cc775826d0ed2362402e8a668ad716746ae84fd0bde1d5427f842310ae217406a8885243e54a2216c59d0a6613ec27c899f1a5a0f6421692350ef6203443987bf070e15ac2de52638eaa3b742804ec79da21cd49318ec72a963b04015853307ea02247758d8507720e1c40b878f09ba02aa763c3f51d8d498e227952c9dd713ec1e4848c9dcf0ec42464edda73e17ea768d54b1d623ad41fd844f1d8f07540ee84f91a4a132c0dd8b909cfb1bfc6ee4e5b892e498a6f9c76f0b0136fe2a092a51d493636313810305760a521f9c08907e521aea689435258902fe44c886a807f3b446df80bf007e13ec24786b51cfa396c6f981670792363272dd2ad007d36fe27d848d1da100feaaf803e9abf1854ab992509077035403a477590761dd2429c4fb09f2111c97880150a424a9201fceeb2ace00fc0158dbe909b07dc3a885030feb4cac34e403f807e1a3497c8ed0807f3bac01f86150a720e2c409887d0c921fd43758b2f1db91fd637c8ee6807f561477585390716204c43e880d0fb2205c05f8d5f09f613e476383812532396cabe86170f4a14e4152876b01e2193c32681eb02f254ec140827f09ae12841a48149109a214c3f387f50f76523c01f940aab0f4dd4281558589f234920a0c3110281560e02592a4aacf117c22995671be5560639a872d09f21c3c27647778eee204aabfc3f1071555f6aa98df2aa23544440b556f8c4e0a52ab6c6eb09e1559eaa98ec6965f13e427640bf965e559c39a872d09f213b4aaf8b0b160e10ac76392f10c4a1c3a05dc0bb017e1da2597cb2f1dba13e4264956e965f3b7427c95712ada2cbaabdc4fb09f236baabcc4fb09f213f41d383a90a3e004c1f5557787f60e2aabac12d2ae74d4c32755718e6a1cb4389556f89b62c7aab6c4c5164955ae313866684a70304129556985ca0a421e2c3c52a85559e27d955f161155960f89563aab6140aab0c0f30c2a4b2aaafcdbf07fa3b9a9d8d3b106e955763aa937f2ab74e7c2fe55598f121dc2aabc75706dd4ec69d8880480930124aaac02f24c1554e27d84f92a91554608192d0aa9f1a3497c554d88be11546e38db32a9718949785549820a111aaa3d35f2a8b1a3424754df8c2e03c41c4880d102e204c3ec87a529bd36be1c092989b3b36bc0668d9caa87012c1d447078e961c1aaa0cba909922e8aa9fc6e703260cf2a9ec34f06922b6a002c539111a22443ec8815000a0e22a03c74d0d9e501a730c5371cc154ee30e86d105014f2e02a93caaa73136c31f88a92a6f4cac34c55358ec21b1a925c75d24954aa69548280aa671af42c955318ab2546a6edc08907ea376aa96c429098654b2a97c6db097154b625c849707ea3492a8ec4ef09ee1b6ca8e870eaa57)))) (q (q (ReplayFast.packedGroup 6 0xab422f81171bc6355c0af85450a1a0ee401385090712203441c82a50b9e55ec1f9843d08de211c3dd850f02fe017c3b445cf89f613f42e74de38772009c2848389101a143c01b8769011638aa6dfc5470a9234b468585470a9235a611b8d549a5f08b418a848e878b069c37e8d5e82cb151c2a483c502ca15c622f84551a5e266a0b2c1650a8e1524696857113361ad497c8d2c8ae30f1401685709ab300b41c4880d0fb203c413f948f2639355e27d84fd1ab203346ab45718a1214342b8856f26bd34beaa583f282cb151c2a481651a59173e72580cd1c0505962a485471aaa14246b4957b02ca372c1e283f301e6115473c43f389f613f470880cd1d410f162b386d282cb35a4abd85490a8e3554284850d0e5a13ec39d8567078a3a846df85cf1a5e11540b2899b0d821a4c24883b126bd05966b485471b7e173c2a48d552af6151c1e28ea108aa34bc0798d590a8a1424286850f07e60ec41c4931d101a205c0b2816110721e9421f843d025e11bc0bc88470f7602ec15c84fd18a1376e29f82b9277134be2a485470ace1b4c0148d2e9ad315242a38d551b7e173c6b48e0d03c21cec171854125e615242a38d55046e372a6b4c5490a12150427d84f909fa03341d392a5078a380c6b483b1002a03c40b3931d08aa111c7084dcb89f613f46bf80cd1ad136fe2b38d9d82261b4a6b6c72d09f61cec360848e9abb3a1c27d84fd019a382a6aac4fb09fa39ac0668e069a5f13ec27e8d9c9a171ad497c4b2f89f613f4aa146d38da601046cc95811a1a1cb439d92ad0d822cba661c1fb242d2cbe97c8db6933f082429794ec8da71cd4396871300821b4c6dd8dc30dfe36b2433c6fb1d211b4e369804100661cd40ea81dd09f236ec19e8da1037636b466183271b4a1dee08182b7052a146c10a46d380823662347c0fd0c3e3ab21c8c1a90155010601f86d300821dec6e7852f00560ff41c8868f070d1dee01f86d30082373c6f783ff0b3e14bc01583911cfa49ea020c03f0da60104433877a914f14bc01583fd24f61bac5974867aaa6219c4cf8e31114e3b024cfc615255a3b644538e3e90cf267c71a954f10cd267eaa9852f0412167c4538ec1255a3b6422988a1101a1f0c2a485471a59229e1fe802b0a5e1a3c1c38eeb07620ecc1dc95791afd1a3e2cf808707fa00ac34748678a5e267caa98e3108a62284409887d0c921bec715477b807e14bc3bd88671c6e554c718844f1142204c43e899f0c2a229a4cfd2ad1c7d229e37c864890cf00fcaa988a71a16167c297802b07fa267c433860f1a5e3b34227861f2586398c1928103056e0a52697c53f058655c43334d0b807e15242a392ad1335219e1fe802b0b3e082443387c30ee61e2440694d109ce22824cfc209006600fc27c84fd0ad63b8c29f82c32ae2199c307852510ce0fac3c48019133d229e2cf82090a5e356c2b58ec308a618549c388a08ef700fc3468d551a5e1a34297802b07fa1dec1c3881710221e3c93b8d0b1c6e38fc3498e27057a13e427e88a70b320fac04080190156065c9684d2f858655c43314d0b87fa00ac6858d2f0b3e0ff4015852f24f60e1c40b878f09c65342697c68d1dc61dec1618d2e9a170ff401595530d1a356c761877b0c2a342a6aacd551c6a3b3c6adc4591bca49e44504d55807e38d476c802b07fa0b0c69783b1076655e47514d2f8b3e1a34297927b1a161bac30792c09a1b14fc94e4d0b8b3e08242978387101a20443e192770ad216f25cec6451a911b4e01f8df70da614c468646d3807e01046fb95531d9238ec5ce86d309f213f41f185990056342c406838908a634369568eec9a17082468546d389f613f42a485470da5342e91787c325aa187c30a83251cbe36347764b9d876255e475583b71b223bac76a439187220ecc6ef4b15902e1e3c13d499fa4ae534241bc0fd05011f8e1c5943501551a3e27c87e28a5b37cc4074439832e13ba157c0e7005e4bec09e40f787724a5a020c0f7007e14b4297955307fa4ab40208eb1055e1a3a020c04101ee14b42ce80892aa60ff4015803f0a5e13e421c87e3902e20443c792770156170437ac1972ad91a3e9568ebd1d1238bc30a86fb25c914b601587e31b221bd475c868f011214b440688170f1e00cc41b813f032e0fc4055483781d6040c3b4820b1cbd14b6347955300664ab410a852d08711f8e017868f29e65552347c2bd0d1d1bd627d84fd007a00ec369ceab019a386a347c2c30e5a1cec347469183c21cb40ea873b056e49bc17188608d1f1b0497c8ed48b4319cc4344439807e168421c8eb108a63af221cc72d09f61cec1f88439070e3b9c35f45a189fa55fc1c485a10762039c20f443987e20e1c3bd84388b433ac46c08ebd08a6226a24cc1fd0eb20dd4739934a88733acc76c8ec108a655fa21ad435070d0fd63b484390f8503de07b8040872313ec27e83b107720ea40258d6681ef07540ee81b509f213ba020c03f072203dc6f18dfb1bde07540ee81b7008237ec6f7845907ea5612020c5cf08b214c40159577102621f440692331aaa13ec27c84970932379c1c092991ba6082c30b84350d1e1a443e185a107a621b442286d308d211b41d98041072d1b4e27d84fd09962e722e7c4fb09fa15242a38dcb019a377a21ac6170c921bf46ee43f389f612320d0ced90d2639da07bc4350722) (q (ReplayFast.packedGroup 6 0x28ec45182ef13e1538e1888af486e307d41b854cb98f60b9aa58c7510fe952962158580a90f015411554518d6a0c8a64ac14b029232525cec641173950fe3398ecea3fb47f47c24f6d9eda0ecc7c8541b80a611e41d6540b9c1a426aa01c123149d4fd6246844b090d4fbe3a386410d314f46006801300f54aee339814925754d7e3a8933b83ee141a987c3ef252d4c361fb8404a5cb07f49724825904a141a97fc12302d94be69178850a5e74d2c7398e4aa5cb1d649de8e4aa54b1a4c8f647f58fea141a056c6b5092502a6339869c800302b400080a8a5330f2c03e527ba656141a05fc0bf0d394996193913ea4af0fc47fa4db19b6204ba92ad1cf07e24082925c1ff0369487e0a593fca42f012c1d5520f8c2e03c414050c381e2173a6afc4571abd366e1558d9a9dcf07dca014edb83ee4c3a768c1f327e922d62d388b4933714dc93d4451898a266a1e2c45107890e46043839082cb00b40b24ecf8e8e54e2726c5351c993b2626494868a0b0d1c2824ec7a9624bfa458c3691161380e0858e029b9707c46e54d6983f635a2516c4cb14593b16015957e8ae314cc2b84eb986ca492a759c02b2aed3ac629b8eda9d570d84a714ea18182506a74fc18127dd3a260fd930c9cfb134499d4e7986c24952735c3492949396e0f793d090a308244284e4b8eb20dba71dc4f9241d03de29980f69c6b021c2cf82449c6312941f44e2f8d165142713c5530aaa1d0a70fc627056a199270dc6730595386603682f92909385602983a89c27169c1f54e118ab60eaa707c04f03cd06de09e81b69c1b116422f90929c170c541144e0787720ed48614e0383ba076c6ffc62b052937ce0fa816c9bc70df42b192729b97132c28148f791ee14aa6dfca9502462e9a6d9c4dd211536a66d48db3185e04745774db3824a047c55b4da9950e2d2c0918b7a9b43178c2954d69816a51a49bf4407816e172c2034d5d812612b41f44d578eb61afa6aac4c726fd350e100926e9a7f172caae4a2d82f21dba4cdd33d27361402453c1f103591dbe0f881ae8d931d44a4145cf8c2e09fa2c0c75103ee28b4a4c457187664db2219c5670da6160421985710a66173c1f983b30d923954078931d053252e2364cddb0865160621985710b9e0fcc1d98533005a0e24407876f0d92045c2c0831102c639da364c5ef086613f40738422886715c41f983b30a6600b41c488170f1e1e9440686c92a96173c6c38ec102ce39dc2b884330c920afc007899b0c4e5452364c5cf07e60e342b383cd0ae20ecc57e46618c4e19822e7c5cf0d92229a697d2b9025d1b2611b83f3076614cc2b386d30ae200b40798389101a205c3ec87a51a5e34fca5c8ddb0532391c3648da49a7f35ec6b182a70d9134be079861f053a4c7417c827e914f342c453499b8fb2045c4cd8e471d3238ac30f899e933703cc016899b0c3e0a84140812f064e068c6d0499b805a369472f8e2303460ff4a6848a78b9e0fcc1d985330e6a07742b38da9008200a42b880f30712205c3d2853f1cce068c097829905420854721800f108f189c19e82948d93068c09745cf87e60ecc299954b0866159c6d98041005215c41c4880d245e1b24738954b057e173c7288ec91d16533c71846c98ace010401483f3076614cc2b88389102e1e9411b8d852972376c14c8e8b1ca2068c36446498a7e19222e7c73503ba189c1678545867a0a42219c5670da60fcc2b888470a660ecc2a28e1f0b9e183c4cd931d053210cc346853f0cc910ce42385330ae20fcc1d9899b263a173c2a28e1f114e384470984fb09f234bc69f84331a8534be0f0873b0d6a381c17282ed15a1266e4538e110b9e187c70185451c3e15c470981e10e76266c97c86b51c0e0b9417c82b9182934b6a658c149337151470f8e1325f21ad41828e068b9f15c41f983b30ace173c2998389133620322a2c57107e60ecc2b385cf0a660e24409887d114e384470986150a8a0ab4705499b822e37fc4cf8e1a914f229c1d884fb09f20e0494c8e030ae2384c2b385330b9e552c9788e1f0c1e0a94aa348a78ae2384c1f985670a66173c1d984fb09f20e0494c8e030916552c978868d1c3e183c152935e908f13ec27c80f301e238446d78e028b9f00b436945718ace15c408984fb09f2173c22f93151c3e3b6422392f1001e0054290851b1a5e08522e7c45f1ada3b622b8c45507e6552c22d83b31d8638c4aa68ec90b3e229a2b5c53f057e3b12284c70f09e10fce29983f2878b0ab41e243f38ace1b4c2b88d2d0a12372c1dc85670da6009439684fb0e76123c346856b13361b041f9829905624d7c30b85ce87e7211c9af894307e5211e1568d5c8c930afc10a456b8a12372c35a8d688a8b553c32645098a123834287c0e7260d14261e08b2e87e713ec27c86150c2e0fcc94c85ce82ff115c326416588aa55fa0b1c2bf2971045e2b385410a92151c08b8dcb2b061b4c2a48547022e372c0b282990a824ee4a5c851b13360aac1528d550b9e3834094c2cf05260054a8d41178ace1b4c2a385491b7e266c1dc802702ca142428684f908be0a941c4880d102e204c41c87a510fa173cabd83f3022e03cc094843f032e15bc32486eb09ae13cc2b541178a92151c6df899b02ca0a942e7957b07e60ee4013850908be0e2440688390a1a045c21f81630a8e15246df899b02ca) (ReplayFast.packedGroup 6 0x558ab46c499199d5a2e859916f046a3d2a612d21318495a268f6845323a55a1e016845f25195a1630a864aac7318c4b1c54238b3e021ca1180a68d1f0824193868ead0725b44a682f785ee1262b40c7330e561c4aaf5c4172bd559fe3aa955aa8b35164a0c567d89963492b3dccdf19ae2ddc5758cdd18e61d3cb15c11f03d653fe17e94fe96c758ac5b156518ea659441ba56798212111ab15c30f2c5559deac485792ab559d62299082ace705e426588a6ace31d5c1ba566bacd6123ab37c7570bf559b69dd939fa73e17e2b35d5bb09dd4ef69de937c9ff30ed47fc488199f61d44440966aa8031d54a004db3823e36cab35cc79170257b467741ab83d606aab34c65b0d81599e32d86c2accb19c4234566386fa0f32b30c6cf02f2135c2504b6396c60bd454a565f8e661cac38794f30cae4b5ab2ec33f1991596eb2d8343069e2dc2b2dcbb106823322abfc55b2afd59663a8927b0d91595eb228a58acab169c20583e29c37386c0e2832ea50f07ec94356538c7e136ca274c1998320fec8e452878142138494356519d6e1a6ab27cc7b291155de0a59577290517fe27385fea00b1d1c8025645ac8a27f41a48a3eac9b16dc38247818f022b12b25c39b090d59261a28347170927ee1a5833f13f5591e1a68347194d59161a1834f13f5590e2648b7eac831364230563f83fa141ab1ec87f0e01036e06d8502ac771cccb0894f326591fd63a886710fe957462f1839b2ba158e6087844aac6f0ed47a95635ac6a58dc52b830913c158de180830313e158d64518a21061e276ab03c2832c0e0ceaa70d63529c20c3c17e8a32ac6b295c4f882f5147558ceb19834d069e27dab19ca09069628ba8d9c3b523652d7e015859f13352d1e5af8b46ac63073c172562f850e18ca41bc617106d58b609981b4ab771ccc39c95baac572a1c17b8a82ac5345541d9916eac4f0d146535625868a327aa16c4e32859588e1419508904b45e41fe8fe4877720941dd555f83ee557ab10c34316d5587e1a18b68ab3f156c1d753918b6e4e425a9cb53186a32941a28b809b7f567c6df55c7ab8e5262062c0c500ad566e01180251f412206acd8880ac3b16dc66f561b83fa07c40fb8a86a35b3e0c1da91acac33466c1dc8f5aac1f145cb0756178542445ab0accfd17020d24652510da2a6414c152910cab3f567c0928b22ac272e142658cf8ac23195c98c471bab9e1c6a5b9c33f06960d345b952d3a5a6156c1e6560f8a3217b2a4bd2c9258130963a0873f0e72015c2438381292d2d4eb078b5306823092b07c34b067e2dbaaf5c5232bd558361a5834d175d582e2d383e6a36b0ed48da560980160034069560783ae0b8aae6c15b2b9a0b9ab02c3b91e01580e26f8502a9db047c273874b29d9580636a884909411e063c08704abff1374ad44b5f823a048c5af47ad9c361fa43f2885f0f5a225c454816d08ba1a62afdd5fb293557f610c949aabf75174a4255878e96561aafcc835100d57de2a98590ab67136cad95571860655c2afac5210a4a17b2a7fc1490ce653faaf9c301114557c617182e102ae08aa3dcc4e70f7157be1de8486abdb05249ba55eb8a4e17b2af4c20b0d1d4ad60bb83452569561e0fb812309b6561aaf3d3730a0557960fb8eceabc7061caf0c2830675577e995869aa9db07ac281885b10b21ea494294ed02d95776399872b0e1d576e2a9858eabb3139ca21ce6b069205dca214da18bce3682aebc7470c7e1a62aeac4dd023e140492bd37302d5463692b918ca0e341c41da8f14a4eb49d48b855d3857e1c3aae8d5cd2911573e1c0837d08fd57361c086310a55572e14382e2a6eb07dc08f93752651572636a81810941571e41f88970d3905ce091864502e51c6e90984848d3f423c1fe8fa08d371a7c38d869aab8b062422555c38e965702a9bc7510c8a1364a9b55c189be13faacbc4852b2e11faadfcd370c8a313aadec1f709b2117cad453db9d3e4f6c75055bb8982075c2434e1982923862adcc123023e2cdaadbc1f7029256a23dcc7030f7206b21b8c14b06e156d632388a2a85b50b438255b3869a4bcaad8c14b0e964ff2a9bd53709fd4f3e27593ceaab3556405554ffa9fe1a62ad7c7990fe556b63a88506ab57006400a80d2ab534dd428055a7850649b2ad2c15b05cd1c1ea168706ab475694ad18b52ab4b047408f8c58ab47048c5d255a1862e1b025a3cb47023e3052acfc11d1b7d56763a584db0a05566e18782f5193145b68b68170ab33138c1a792f2ab2f05542255595a0e20ecc84641b7803206140db559382924ff2ac8c28325d1563e0e288b2ab1b052470d44bf897e12e40c692e2a74f1d448fe4df3a74e37caac5c67108dd47f60fb91fcab131d542835585829205b29ddc75509fd47f69dd948ea35f46bc8fe558382020572ac0c67305fa1a72abfc39b0bd955f63ac93fcaaf3042c0f35577827605c28b0d1611fce0fbc7ee46ff8dfe1bec8bb557186964bcaab3c1930316112aaafc75102e204ec34c555582b60b92aa7c01500ed46e67c783b52371036e90a80daaa9b47341f8901caa8f47a41fe90109003212c400553b8212112aa9ccf87076a46c2a96c6bd0b29543608e8168a9e71ccc395950c82e71a7c44e87ad02df05cc0e0816ea9db07140d645058e961412177c2ef29da276c17889dca9db0bf41848a1c85df))) (q (ReplayFast.packedGroup 6 0xfc2998e371b763b7ca628e35047e53442e083491d21219e10480870ed11e7e11a836e89371e7c9d68d89004e5cfc24d853d1c6e36ec76f8209010e0ff429b9297101a1da472b929b1bdd1e7eba28ec31c6e36ec0438edf07fa14dc450859f0f3e20446f79277058617044338ee2ae930f1c245479f9d86395c14c8e91034604bc3cf878901553b0eb9e8ee30586552c6f784551d855d1eaa58ec2ae8b00ac6dd5697840e5a5a597c3b107662cbc75257438d62124ab9ec45f08a65cf46f75741a86e4a5a24dc4fb09fa00ec01e849aae7f0ec427d84fd07720ed401f972f1d495cf6aa98ec29caf03cc0788e56a7df185c30a8e579cae55ec76147078e961c1a899c0f308ae10fe30a843e9c37386c8288453208d386e22f8455226506360c6811084eb0bc413a86730da2386c44b93ee9c371f943f68e1aa89f138c0f8944e9ce75bac7399670ae7719fc23f45e986d217a43a1573983fe06eab97c557074d06460c8972eae6f0c5c6a1573383264f942249732ae6b064cb99c6e706755cc633f848925153ade75b8696aa27344ca898d00ae5f063400f572d8b061d0ab95c1df090d5ca636d84c0abb3047caec53e583264f9236fc6df0dc614aa914c00d24515c9e23884a51c621494222572584c6521ab91c2b724615c8600a8138ae3f00c403d571d8a821642046d22f011a091c0bd876884ff187c13f571b8b3a0f62b8cc5cb09ba5592a13d589284e11bab8bc6fb0a6a16ea9f0c0c127c15c5632986591b415c461b386810e8505060f980670281015602a9710ae2719fc3604a239572019c51157118ac60eaab87c06d00d6276ab86c62b05215c2e0338a889287250c4e089d50c8a252a4a1d5b5137e19044a155b58c7e56d2314c62d0c521d0ab84cd2b188a1904694570787f603dab82c5590459296e57d806714b5188631186210e855c0e29f8666899f1b3c2678700a89b04cc09a80c8a72f1d2c26d86470da2513427f4e7781824e5a73ace771cea079ab80c5d70432221a2c3c7590b0d5bfe3ab8586adfb19f433d852aade30c2cb7856fb8ec60c646a153c183f24f02b7cd16308a645cab7bc6710d395bd62c59534a48f54a49239516ade707e403393c1a7820382b78c0672af9562e0a5958aaddf4ea492d56e78b0a5b9ab76c6db0dae1cc42448d570cb2565c1cf9272add71d54a4e4ea78ea20c0c75386c8add30f7420956e78b1249cab72c74f293a216c42e8899110a1a54b71c7230bf95b86187937cadbf136424c56dd84320b32b6dc67f09095b6629c876b0c2e55ca435c3fd10d558de2af8742a36746cc7c4515bac6e456ab6bc347069a328a9f0c5d728324f8412a472586c2175c3928254adab189422253c38b964f0ab28c30d2ca15b4e0e881d9249658b409a80c2ada316a41f156cf8d36227442f935eacef1d3cb3b54cb82b638bc927948729955b3632d8714a77b1d4c2c3c1fd2779160e2c3858324e54f8641a87d486df10cc01f41318eae4f841b7412b8262000c09555658eaa5592b65c1c708095b26a93924b09ed5b1e1a18baead8b1d543a58cfcacc713742628b7e9c9b00a47264841898a2102aa8c2b72aa1584636b9610ab971a14ae5558d85fa56329f4c5d727d14f3e36d93ceaaab1a2caaa54878ac6521a756c20b1d592d561b08b548fbb05243ee52d3acc64b4ab61d6c52d86337ab62c2f3061a3222b61c2fb18e55b060ad848cacff59fcac44e11881e3842b5fc30b2d770c34591567bad7659ec66f56bb861a0c445754385a4f20e1258acb15070d495e0fb9256acf70c2c5874cb799ba32dc1a08b94abd727144e5842b1379574e2d383e2ab9b5734927559b873638baa79cb7b099633b29aed30309d648aa440c0e71101477e8ef84552135194629c802d08be4d7432848818c0a2202a6ac57b10493b763aa8edd2775220613487330e562204a79870f2bee196ca6b95d329aa1ccc395870f04c6566aa6ac73929aa0b84430968aab375a4cb5e80512d7530960fb88ec91031ccc395870f0cb609a444095d3184a2184a6a82c32b353096a7987330e561c3c32d95db2cc65aecb5f815725a52206a7987330e561c3c32d95db0e26130c31a8269091e5b0420b83bd04c657acae996bf10c25af410682c3110207fc925931b03b23092440d61b2cf622042809161104a215c1e7857b105e339ca0c8be0ad831ccc395870f0cb6123c38984c304d2574cb5f886109315afe0ad96baad7b157411456bb8e720ae417156b998f20be457a488191022bd2acdcf4b1fc2452c8b8911121ca416493a959b2d6f068c6e6488b911659c2b5ac28326715acea44848ead63154cb57c53d0b215ab62ce859f21c15aae10c91fcad5301b457a4ef19e0a08cc77850d389861c4a795d0d31f1e08cc79550d3846e08c486956a78a7a576aa6ac7330e565352ae9c7330e56574aaffc1f1023e57fab52c02307fa266ab51c3fd28455a867a190afa15e08d48a745ed8ab6103c2f6569f8af659b2b4ec1f72b514f0e44593c2ad370ee477b566f9df60ecc78251bb87720ed48dd54e98afe15f46a3488b911659ba9d0c08f29d117de3aa93a10bed5a66101837aad2f010c9655057a0c2114c82b569588a64a32b49c55d04555a46013928ca2d7117c22a916a9f033e0478984531e393e0622f84551f015a3e30a864eaca315ecb2855638eaa) (q (ReplayFast.packedGroup 6 0x108abe2c0a119855f0e2db85fa9e2717ac78951ad92c21b3c9f2897e9e270df41bf80d108252446465806711d906e6bdd89111e2606e48d651d7a3ae115484951ad8762005c008837d091a01ec8d641b983720df41c097bf0cfe481c24357c186fa0dfc2ef8412af7f3c4c1d885290a3a0e0432f849323a3474422991e6af7b0e048e8845521153deea44848c83731d7438a87130e6609b41d8837d06fe107c20981d903a24ab40dc4f13a88e136426289a092235eec1c1891080ef23741d88017002222fc03b80691e26113c22a8f169e270e04789845b1ef5511e0c49446af770dfc60c8998af7326dc47a57b186fa0dfc05a80b72f615ede2638998936f0df41c08149029626dabdac343267d1c5e0688716af670a0c71b49b792ae52244db57b193561c5c49653518d020b849a895f0af5f18b422257ad8b6e498aac6c1f7200a1facac64c27869e2d225b9cb4916e6309abd5c311061a2be2bd4c18109455e9e18a95a6af4b1d0c25897668f030d243c05167a0ba11548b357a39dca0ff46de57a186861c121ddc57f07755e7e2778c18af3b131c27084d917455e6e3ad848d0d8d5e6618d956f05cd5e5e0a482fd290957361cf868b2b995b1ead18a93024a2b0ab0ac7270c65331e3ad86c696df5854b638b6f069e331ab63c3412d8d5e56312844aaf2702442d557918e721cac363578f8ca6196429552a5a54a47a2ba5c7632e955e3657c834715b55e2e1a88ca8af1319fc345831eaf0f1d7ca8c5785a11e117c8f657838a7e0b0c3335437914200aca1b57818a220a02bbfd77f2f0247ac15f916eaf03117c846577f857a45babbec02d070d5dee0188074aef3185c14057778492521a577c7d515dd3b2e1938ecb048d5dd601683fb08b634bc1c3516d829645b4ac54b5f8df62d7ab77c75b0e1e1cc46ab547da73613fa6f4c1791bd1208eac4885b104651f2ad6c57d0eaa5bba982c1fb2b5904ae982812aab4b1a2cad25773894a58e2bb8c2bf057249b2bb6c109094a59e476b84750a4a5db221bc03d24661da421b94c0aedf14f494e576d9aba079abb5c5a909560fa2bb4c40900a95d9e314844aaecb024420683e4aec712acb6857618ab25d7e29e8828aebb182c2ca572d8ab220a2b27c08725954f1620483aaa443189476bc4a508953b4e22f91a49d7f137424c4e8d86824f12729c5c124424b1a719c177069206ba700d64f24d937a60f884cb255e4e6c25046018eb61804b964b678a3214943334b4996922dccb248b66843f087c7694db588b23aca10fc21f1dae36d47348e529b6b36d401583fd1c66087c76b8e011d1a068c9568de89c033734746421f9b6a087c2298ebf1d1a1bec7008e530a6e0ff4719842d2442533a10fc21f1c65507629e82990429087ea0e821f1d7d5d6e292844aa83b36d47008e5325860c9c746421fa83a394c30b80fd043e22846da421f8b3e14dc13c8207101a48bc3e18db5010e38d410f802b0ed150762cf853704f2081c7408e011b2e37a475f802b010e22840798615101a1da491787c3043e38d2427c4fb283920ce3158296880b0f4436a81811d3e128c42781c310661012607c61501e6303a23ec2570455038e23e83ae81bb03740e180e2aeb31d3c401880511322214b71d6e30d395d5e1af81490f755d4e0eb833a989b1d340bc84d718994f8e05b93e28947140c9cd84a2ab831e5c42e85008fab570413489e90faa2a3c0f69753255e1d54130940f154d5d4e3ea9753151d5cde1de8412ac9b08c411a869cab8309ac590553b8dba4ac29cfc7492c994a2e3b19283840649ba591c5170a42199a58fc7631a852c769cf937e84eb0d1c13a47d584c22c1c55387d5164a09ac59087490b6e52b4444885f2b812c4e3b197368fab1f5413489e88fab09ac100875f24be2c7c1bd8b2104c22a9c3ea85cd15a20c5c58e8b2316261d3c2bd8b070bfa4a0c75047d596421d7c5538219016a173412a8b070faa217c945925f163d4a2e6aa8b20963b07ec59080d504020dec174875f06c60c5c591857b0fea2c74345815b2a764a2c2ca8afd00fa5d560358f84aa772c8c27e84932dca5d1c1cd8635154e52249a485eb01a218a4a9d5463a8c60b32ba9c4e1160d5d46186937ca7e3086405a85cd110e4fc4070574f86265552ba6c617064e09f239fc7330e7e1cac7139268ae970c5c34086c6ae8f1734aadc7552ab65baaba2c4a7088945ae22a905ea0af45ac82b573f8a3e149414a95f0ae130c1418888a2ab7f5c24ada95beae7b58e4a4455f392ea007a478c8f1003d560eac195f3161d560e181830f157550ae0b781f5285509fe07e827eaaf3560c0f35435a86a0002a71c5370a6614e48fa53efa2c6115482c4ee3861a538a76fcb31061633ea761c30b16693ad628f85190b1d3a96291851d0b1d3a4671794872aa9395e1b381532af238de34082e29bdf0a1416f4dbb98aa06d26c4c029034602aa597c3491941126e847845523a510b62cf85c0847f2e442718d2a8087126c01f80432e7e2cbc6c44043885a126c369802d007e045c2998389047e2034021836f1dc64fbc71b899f1dbd010e27c84fd008602041f28eb507e236ea216c49b0da65cf422a97471dc508fe24d803f0a661b4c0168387101a205c3c7881124ee08fa021c49b0da600b472b82070ed210b40218ea4847f48bc24d86d3005a) (ReplayFast.packedGroup 6 0x24da486c9a7137e13640fd850110ba1e5c05a890c89730dfc1c084c12a4e12e2a2dc75512ee269c4df84d903f6140442e87972f9224dc78989b328b60fdc62057c98eaa07eca0f57bd83f6503abbfc3612f8e24daba9c5290a3a197c4d389d1137e0e044ea84e50b6e476422991f29ed33da41d98f8a91970df41bf83810e621ccc46557298a6615c42a393869d4f07f475356cb86fa0dfc83c5373a6e622a2b33c35d06c2248a489c0b7016a244c7898902ac7b5f1c481481d8a62207443855f383d607cc45f471986fa0e043388718ab9f0d341818e4aa8670c3413781b88ecb1d946a15345906a1ff41e896cb278d4c3e10b8e76935b23cc0a589ac91f30dfc1c088f8a6170d249a2530986fa0e044aa948913594be61be83812fd1497613481b8a38f05f49c947198ce61c62497c37d07022484a44892ea38b0df41c086710ce65f728e1c72724dd3b862eb8ee0a36f09944704f7184d63dc24e1c9c32912256a8d6d63d10b142ce17695fc989b0d3c6265081869e4cfa83cc0c708253ffe0f9806727e13dc61a181b89ecf02846b44ea5803a005c00d801111e1388634086c2984b07743a14497892e116cbde449786fe0e0483c90812116125c2278c2484ff14e430b827f0fc2224c7104e418d020b826e5c187066d309e8bf83b3233530964dc952f288e5f4c4e0497d86fe25f25b9c26b037127266138b72928325048e249958bde100c212494187de25024c0c9811317039c2324981a60211924a0c3fd1ffd24462ce83ef0b791196488851d0a460df42328829235d22ee14182e105be1cc4ba94465afc6244428e852308ca4c2445d88291282433411889c8928308dc11a898b216522ee48889811e4a3e14119898b1e95119645d846513023e1429982331e4a4d341248f011f0e2504799802b10ca38d24c0c9110a3a148c414446586fa3d9c4888381291226347bc84652fc63d2c1898315037223bc4c881f50ea650ca45dc9112fc6009c45d837d070226044ca89c91316458c8aa8fe124ea45c48728547010e03dc4068437133d262e28e929d057e23b44c549c9aefe262a4cac37f046e08c487f91c323d2433429b930f269a203412492f8930f09b44c749818a3a148c72088cd00ce23ba4bfc537261d25f680a83f1238d25ee2e685cb12523c4c4ca49778b9a172c4d98f13126d25d629b85bd24f24a5a4b8c7310e4e1b0a4a7c75b2ccd25061bf8f7107de3e1a488c37d079a182c488894f11b22504be381b912663a949a6876311fa019c792821912ba0c5c3408961ac6249ba4a0c37d079a182c4888940929f09a40dc89418eb258fc431880926fa0c2c47e492583ea0c2cb3849118eaa2444b1f96eb0a0e06e40fb8269117924463aa837d079a159c305885d0f2e22142fe85f90b8a17342e58911082e098c495491186fa0dfc2118f13082624a446080af03f624361fe80de91db0e04425cc71212211548ea48318e621c3a3c9c4932b9d1c664af9489139117de1af8361124106e600e801700360044af987930371165e26393da8373165c00e8017003600444b884172be606e44c397c7124a0d841c0897701821c644bf8e3b2a5e1dbc48684c302ea07c428088570efa17dc4be814b11d91c664bb81b9130e5f1c49284c707a23a849ed8831105e258442588570e32316c4864719a4ba1c646e548cbae56104a2cbd7c704e2007400b801b002257cc2cb8977082a25c43c9c38312f51dbe1bf83812e51165e46581fb2fde130cbe389250ede165c4bf476f8372261c0fd84c306fe0e049f28e3b0db624344bd80a1188225840bb81b9130e1e4c3cb928510ba4ad43b788a912824c2c32d93188b2f5f34750441983f6037a0dcc1b90832243426184c92f9506e63a581b9119607ec281885d0f2e5f1c49280b5122203820dcc1b9003a005c00d801104da26042db95f2837325d44a7898108322434be389250b2e511c4bf95c310ae20bc7508977082a06e22cbc6eb0b2e1254276498583f651a4281459792ea137c4a789810e961064486859706fe0e044bf952303121cc4393897b184a140c42c887f0e0218d431f89850832243400b8381235a492cbbd89111f0146b628e860b253a1b024a7c94f09865f1c49285cd1db9253e6128419121a511c4bf84c92f8e24942e692628bef0df41c09489129e0524476459786fe0e0436891ac89d3138c0f8874b1cfa4e6c28144198bee13a42cb8419130113a60f8874b12ea13a4be3892506fe0e044bb850310ae2164417928510fe3a84a0c897f27ca258471983f72f9117de0f8874b12ea13a40cb86eb06fe0e044658c190a0613cc42c93e5250a5f444b0459783e21d2c4ba84e9032e1bacbe3892506fa0dfc1c085cd0b2e16dc95788cb0bee216420b887f12e25f244b093e509e60ecc8db57c784c65f1abf7c37f183225d29cac74f27295fb63cb885d0a054e5605b85cb0af64e52bf5c2d7045923e647c93e511d15fa6462948911a55f9e2bd9564afcb073493757e38a3a004410a57e18ea21d544e857df84020deabeec9072912245abedc79901c15f663a7857b028154be1bf83812a5d5f5e2e59400afab517c28288b8afa7138c26d891480ef245403b890eafa3028471957cf891219fcae757cd905e215c28057c784ca5f1a0dcc1b912e15f2ea23897e8f73049432387b8af930d2438257c79e26))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c33984048e3302bc26684b90e321e4c46d888f0ede259442b882f04ca506449148c786fe0e048df845323951c6625c837f07021c648e083fd1ff91c6617b84b906fe1154161907d07fa3e7225cc2f709b202bc1bf83810e324f9425c888f12ca0e041bf93e5015e38ec48487930ea213fc42e8797099a09b447c80a1118d23e613688f889731e4c057838106fe1c649f2875109fe21743cb885910fe133417b85290a3a197c25c896f0d9618fc4be870109260fdc20a841b12ca23e662088c691b71b7498c488f899a10541be80af0702260424594892d062dca38cc4cd015e23fc38c88f307a223e238cc793099a23fc17b888f0e320f44a5293088e330df41c0871912b5223e3c986730ea213fca4091fd10b62264b2644cd8f260bdc44797e107020dfc057896b27ca236caf589cb099a243246dc88f0702236c4e297e105ee0dfc057896b27ca272c2668793121b13fc42d889906fa0e04a44895d0ce623f40a482fd2b7a1a6246dc88f0f26160447e488f815e0dfc1c0890d0986223c27793e51212236c4918f1304c6108a46dc7930b9a5f9a447c90d098602bc498888f1e26247446d8923118e0ff46b4491d98b62472447c90d0986108c13481b9111e1262498c90d09865a7c3c9491d85ee1e4c294851d06fe197c48e863f0b41247648680af06fe0e044b793e509d9243e8af8fe2921b0dfc60c440586fa0e044b4948912990ca6181953685ef0bdc4e080af12ce316c1c0837f015e259c9f2979e85ef02bc4b386eb07020dfc9f284ed2f7502be4868329122a10143c980af0e8e14a428e82f70cbe137c487894312622474be381b9125a5eec27684b90e4e350c18988f52d56255a498c37f0df624be1f783fd1fd92476bd0938d2695243e368837f121e244c2db89bd1ee2463a489c37f239d243e26f83ef235a570a486c793015e1014294863f0a3a0bdc32f837f0b434c7c92a4405815e1e4c1be838113321684a448405003a005c00d801106fa0e04a44895311e20bf4af248d585d2350a465c37d07021c66a4485a1891e2602057c2f70652247c2d087930e3227041ae87511196273c262876f10ae21a42e288d5136a5b2c4d484ed015e5efc20a899291ab13143b788d510ad232e3c9875105ee0ca448f85a10e320d74a2388cb098626d427f885710d2175cbe3893891970bdc194891f288e1e4c3a884c306fe0e04a9185a10e320d7478988cb127213fc4c08857091621a420a85cd13a523564248e9f13511dbe3a884fe8b430dfc1c086cb0daa548c4e743298b421b4419445a185ee16844e786d50651168617b84b90d960ca617b819709ee1e4c1bf97bb183207c44d483492ca50bde17b952f09860ca42d0826903720d0499f45a186520bdca9784c3070238ec3c98751238a13fc42d885d113222142d0891b0836243c2bf94330d3916862bd925b2c790ca617b952f09861dbc0ba83811c760d743c98329117e1d440fd850310c6244c46e837d07023b6cbab97dc86531e4c3a8838105ee38ec194952f0ede076c0e686db09f21e4c1be837f0b4206e43af926f05d24c04232966b0e8619ac994885b11321a6431a870e8b430d0417b952f09861e4c18692f286530bdca9784c30ede07640ba835d0f262344bd887512f72493217bc79306520bdc3a8826d11aa07ec283886310125d445b942f786522dcc486934b10ae212417b8e9f0b4223fe20a88fe85ef24343c9837d07022664420899d29120bdc4a9490d898a5eda2d0c793135621042d048ff892626022d0c2f726110ca6bf0835d0f260df41c08329015e26644d1897b1342233c42084c50daa4dfc2d0899c880b19cc4a940af8f260df41c0840511fe3c4c05789bd139624cc46c8841030202d40fd89c5260a5224431895d2eae23f2057c40511fe3c4c48681810daa3c4cbf0835d0f260df41bf84c709fe218c42f891d10da17142e68413125a2304057884103f624bcbab88e0923b19c4339892f0efe4be2486c9b91262235426c85cd03f635a41fe9262880b100c211432991b623fc48697c70652172c2eb893286535f841ae8793080a26e44e5893109b24eec42b885f251e2474436826903724cfc1948252923b0df41c086710ce6270a486d7e106ba1e4c1be83811332268c4bd89a11082131436a899d27761686a4488570b42254a202c4c7080923febf0835d0f2626ac4d889af1082131436a930909fe19cc42f886d0b9a5f1c49548db882e24323c9c8db0f2625b246dc91d06fe0e049f288db09da5d4a46dcc5b11fd1e4e4d3891d13a226fc26c93bb10ae21244bb97e111fe236cbbf837f126e27549e789cd1d3e1b5499e89b310d2271c20b866b0f2524de4d3891d13a226fc26c93bb10ba22144bb97e12f85247646d841b11b62436249898a91ff247446d89bf06fe0e0413481b911fe13bc9f2934712d923fe4df89a709b20dfc8e448db91b624344d389bf09b207ec280885d110a5f1c49b899113aa1d2ca5689d116e6236c4d389bf09b207ec280885d2f8e24dc3cb88ff10152646be3893711b624344d389bf09b207ec280885d110a1e5c42b882f06fe516c050891d279e273475089b328d206e43ac880b295a274420a806b132151a64d388db121a07ec4df84d904d627444bb9262a8b7236cbe38937016a269c4df84d903f651a4280490d91b6516c4e8890d04ca) (ReplayFast.packedGroup 6 0x99e10e83d30036080c03b895d12b223940a581fb290a1eac20a8797244a255210ec0d50036005c10180af0a3a004403c821d12a22574294807b04cd0876008801701aa01e400d82030a4608b403b821d131e0bdc78f821904ca249a17bc011015e147417b826783720c6410a421d8022005c06a807908ca006c057851d06fa0e0413386b50d7a3db410e8f65042a0af477d8f551ed63934788421d8036005c1018523045a0ecc7948207043a3e3c1c08f7d08a618541bf8f730a7216743e1880d1d8a3c12133c01b0022005c06a80790a4601dc28e837d1e8a0ecc4148f4e80f701dc2c3401b840601dc057807b07a6006c20d88fd137a32540fb89a309b256a4091811f1292246cb7d84990371006e1018527003623f403388d880370f4c00e80170036004420a826711e2019c467452791ca019c462426780ee5f1c133806711a6234446081f709b2086428087eb2935099e47988bd11ea23840fd84d92e024edc280407b899e099c136807a84cf133c4c3805908ca02bc35e80170406148c116837d0a4e099c703806d11c20864472452780da23f2267c7930bee23ba1c7c76129b5080e05782030a3a004418a821484070df41c0948900ee080c1c788fd138a052c4de875909324dd426184c51236511c4e5407b91fa01dc00b851d0a4600441be898f00f616440368496871f080c13680af071e05f49a68f1326020df41c09489099e149c294806d0bef01ac45e452980ee0df42fb8f448a4f23bc4c6814b0e310e3e980837d0702522403b85290a3a149c291814303be5f04267871911ee22f447988ef00d60e3a38cc1f50e321e4e036806711991c6603b837d1e8a05c43d587970bee262491288cc8bef0ecc3058f4e899f02bc2c586810ec21b0413284cd815e1a0428e8523002257c415c8214897301dcabe438f871e3d1224bcf4507663d3a21dc3b50772455a101c0af040606e203bc981092e10ec1d8807706fa0e041798f7b11c9125e5b981b904d2125a17bc1f90eb2141c17b885d13121e5c789880b124d12763aa82f6887710ec03b88ef00ee007400b801b0022125c45e88f503f6105447888f309b2140442b885d251e1e5c03b80b701c208c473b91b6892f01dc45e88fd2dd607ec3aa885d281e22144708f1311e60bdc2e5943c887701dc17480af092e2394179843a892f125c03b88ef015e1a0403b82e9082e12e417f82670b16238c9a68329117623d4480849d11d112e603b88f311fa1d640fe85cb2b12215c42e928f110a17f41198e7704c6238224bc2e9092d12761a1936e80ef01dc174830b092f02bc21dd28b03711016b89848d0d8901de980807687a75f3c057407780ee1192194c75b2cd101de174807706520c2c0dc4329815e080e3b197c704050b260e7926e80ef0ba4057830b2f8e06e458f80772cce0b2405784892be60be44a68959118a255c49089070296019c05a8177023e10ea17bc0b728c90b26be3934d05d202bc18581b90ec609ac17c8d4324de57cc0e7817d12422544ad6895c80ef0c2c03b422fa42a202a101d26f039e4d340be407785d25f1c0dc80af0ec6350c03b926f039e0be49a6895702fb1a04172407785d205f405781b90ec65f1c1c0837f27ca007400b8523002204e4164926f07a613c40e7849700ee047c841845323b61ac48eb97b3045e08cc8154077803a004409c817d07020dfc9f281b909e2125c057876324de080c0f497c7123e240c48c8077117e5674244885b10ae245c421928f0856052c23687230cf2221c483821711750b26174817d07020dfc9f2837d05925224182894b120a251c2748944859314a4174817d0a3a199c00e801102725f1c00b852307020a4c117902705ee0b2470d42f78a520074174817d0a3a199c00881390702257c483893b0c8e0d448cb417d815e06e43b186dd24de073419e40af880a0e041bf80af27ca127419481f70f261d4400e801106fa05f409c8915238a0f4c454885b0f521f9c44c869d0d3231c42479489120e523c11a979682fb0bdc4cc80af02fa400413983290f2612e42668529003a1474008837d0702199409e82932d6623b2266c0af02fa1b7417b95e312a512e60fb87510ce605243d640af85ee02bc4b1449d85ee02bc4b1801d065200440cb813903ee1e4c3a882f706fa0dfc1c093e5133213bc08f84dd1b66420c2478453291253fc4a9440586520c443c943d3898a137448c432985ee3a9203bc01d002204e403b417d91961e4c19484cd09b61dbc42d8899015e05f4202894c82fb1e4c19484cd09b61dbc42d8899080a0e041bf93e512b65f1c294851d0cbe1c643c98751099a0ca426d876f10b221fc26786cf10ae20bc42d883d10be218c25c80170a460df41c085f7045e24842eb80c128324fa443683d507a619ac338866d0cde256424388e5028607dc3dd849d02fa11848648537005a5a5a38cc793065218fc26644b98972133617b89a889731e4c19484db0ede1d4425c8f1305ee26042498415082e24a44d197bd119d12e619480af0f260dfc1c089b512ca4f9426d876f135e216c42b88431132212420293090ce210ac23681c52725101633982fb2bad0ca64cc82f785ee136425c82f7015e1e4c294851d06fe0e04194865f118e13b49f2896f0c7e4c7c489432985ee147429487190cca1334057879311b624f45b986450652)) (q (ReplayFast.packedGroup 6 0x8540078de10e6a077419e956f255a391c1538dd29bc30a642a28de105560aa49c18ddc9bdf002c1154de18a8a0a649c18dfb054e3a722a2c6d305560a9c2a2836f1d39151636982a705563a74369829d054e0a6410b82e91c8e1cec0f082e50e6a077431385449b870a949ac4dbba4a620343ec80f10c2e430c29c925316e6204c17e94fa9b6b00b40138d669b6713ec27e8557075d368607392989b0f0c1417f8ae896c707940f081d503ba2d8a6b4c3b51b0d34c62ac85909a4b5dbc6ce4c5f834a5dd262ac4fb09fa5cba612cd7b076a3a1a095c02d0255303e327851125552e4e15296d8937b26f45c64b73a4a600b4a884b639cea361c0b38dea950b0c34a7e49d580165c824e9c5cb0eaa17ea4e8c60f0c2a185c9788e50939f1ac41e393369387130c39a872d0e26270a184d58319be2bac1848c2a939b336c2648ce09387270c27c89c99392136c2628d309397052ca5449c99a56132469249c78996138c69849c5938a1374b3e49c5972613145c843f3807600f41f949c387f20fec6e147118896189436b87109383191c2738702937f1d2c9ff49bdac3e2dd225dd53d150a0d0c54342c9862612ecb0382e30e4e0b224dcc763059238da4dbc3192d3126d6006929e9367040c15d813c9363185c29a86fb0b3e193c446922f0fb23b2a4d7c2ab02ce303a23fc53908b20fe437c87772589055623f8155090126b629d86b30cc126ae26f933e93531d242db94ac91cb05e447249a78eaa17f24d1c0b50d0526863599408933b13847b349998c7e047c78e49938a76199a4c8c0531c1d263e2c485850a551ede05087b68dcf064c37395e0931b137c957498b878e12324c4c30f277914762c5851c819f033c00f498783f6594a4c0c6252ace4ba2341c1fb271511fe23f8e2f0d060a4a4becde1072d25ee2ac855700ae007a4bbc6db0e1d25be26985cb268925b636784c910d2215ca08496b8e721cac360496982460c040a58df306d9259e26f97ac92cb0ae44b1d4b32add257e2ad963692bb19c4262842b268622a21ddc75103ee01b41dd401180225e3a4adc0112cbd1b7e00886de832300440c84959802236ea4abc01118a9255600896d292a70044b73495180225bb22c1c0110b05253600896fc92970044a26494980224faa4a3c0112e292516008963a928700446d040c38022030a49ec011292924ee00892d692730044996493780224bda499c011254d24c60089290837f00440df492d802249ca495c011242124a60089212803f004400f452b802214aa493c14b2af9248e1e18590924315ecbac491f8b1619fc2449534923b076c61248ff83e223fa1e9c30d07a5246e1b589c892330a8cba6473f8e821cfa48bc1f72b5924560fe8e7292270c54bd9490d8eb258fa071c55f01c524263169744920f14e46da490582a637ba481c7592d89032600880c892030d7c95d48ff8e9650b247ec1eb2ba905ce18481728fbb082c3ee48f986d62d8a2ffc1eb0bfd23de2f395d091eb1d44a4548f383d64012478c33f2c9123be0c1962c91db02d476d48e983e24aba472c4d728c1238e1f888e18056534246ec1fb11b71d54a0796ea91b30804a0948d3a41a4854468c74b0a0d08ee10c8e7926ae08ea467c265084523362bd85fc893b07cc033849c9197569424748c782ee4a1a462c1fd24c523062be88bf83ea0c2c00d48bd83f259c2447c30d0af6006a3f5c1df04bd1eb60fc93c28f270c2cb794719823a1806033816e8bcb138499f452985c20b7c39482c88a4f182c2c745238bca097a1e9c57b07a514761c786c50d020c6a267c0110c0113360f58e6b09c61fcc42f941089771cc439497e5067508be117949e88cb1d44054442588e24f2a002c617000a19321e9c1fd0b96006a1c0c6a30d5a1d0a1bfc45b08aa45921bec7390e561afa133c67d0ac908763ac93c084070d345cc41b98b3e036e013899a815f0d2461c407b83e2138405080da80f3130425d86db09ed01de03b834d06962ea203bcc5d069e2d4200ec4931c5d006e3ab93b0802f0ed41d98f5e8023007400d87550bde01dc05780170a3a148c008837d06fe087403d97c703721d8c2c880792fc60c649378425099e07a42018f511dee3d1c7a28f4f2b1200ac92383b304cd0546243848c803b05441b5801d15de26dc13488d100ce119200ed7c7015e080c00d801d11c62384b7d826911ba51b445e401d815e1d8c03b801d00220e04bf183192df604e482b92832f8e4d340fb83d3003601dc26695890a52216c03385270fce234cafe88c08bef14e41c44529803601dc05787552b264ff40a1814b12b20c5c0be44b98eaa519a232c01b00ee07cc0b887a910b6562217bc755295109be0368f1884cf503c493421d80f64972101c2992fc5054603d81b88037087400d820300ee099c17b83d300f65f1c0dc826f118a234c46088bd02a20864afd42f784ce087400d820300f606e417b826f11990bde0dc97c7002e148c11680af00220df413788c500f22304232852904321af479183b31e51099e101895d003623f40a48267097206e2133c21d04d2236210ec21d0036099c17b8267043a0f4c00d8077138a23f433c8151290a5f1c3d389330fca5b7217bc3d3082a01dc0fd97c705ee24ac4d688f3083702d462f948485ef5f1c0fd92250f221e5c947885d2e02140449484d91259) (q (ReplayFast.packedGroup 6 0x12026dac27b10ce1e126d9c4f9052536b630195f6896b12d448e4da58b3e394a6cec6db032936660c5801e9b2b3d6c1da917e9b235164a2f4d858d1a56d426d91e69b0354fcb1c4d7f838a23f2164c283059135ee49d8d758192097a6b8c23722a135b6028804d008535a613483209acf098c1134d63aaaa1122692c53926d9315615290c296c7117c3b592b90bed2b0600c813c957f2afc227845921112afeb3a909682771d44ac0813b2f2d274634095a0939f15ec188869a93871b441a4944e932308049b2498b87ce0f942d484bc92bf19fc24486c692670f041e48484807f00fc4c848e3807e50ba429c03f12bd133e01f84ce870300fc1c04847807e5c32419c03f2f49209e01f97668f3f00fcabc4743807e20ca39dc03f2ed917a601f85e88e6b00fc72b472d807e59e2348c03f1bfd18a601f86288c4300fc310462b807e5c4230fc03f1c4d15c601f92be89fb00fc75c44fb807e548227cc03f0c550dbe01f9470821300fc084425d807e4b720f3c03f04b9079601f882683c300fc97741dd807e3b1a0eac03f2545059601f8932822f00fc9224101807e48fa077c03f0201029e01f8742808700fc0f34003800e000c053404181de0664097403f8d2200fc1d884fd09f60594aa18ea307661cd201fc16503ca07840ea81dd0c3e1a441e083cb1d4600fc08b8ec10082010c1b78163046639d2021c0431db101060208db68087114c2998571102e204c3d2887d0085045e30f81650d220f2c01f83c11d46016408b954b2aa655ec76c8deb1caa117c2b8872d0c2e2034b4387d92902430a021c45f005a045c4e1804309f2494437a968e8e6b368401f472daa9655ec76c81a11ca91b4e10c93e08d233bac0b2461f89fa107c07381648a8b148428d85908a1302dc341443395de2c941f9c34315c10fae30f8280863b146c2c741a18a72370a0b2c3eb02ca4e0c6ce416589f606844c5816507d60c7408b87350e5a13ec0ee873b09f21b0c4518b63157a2b0455f83f310823b0455a957b067506861f5831d02ca045c396873b007e1b046b681a111450fae18e816509f60fac2198509091e2d8c27d848f1db237ac27c82c51b5e3b0422b96bb15dd142621983eb02ca1a42219c31d0e76059439686c10d8613ec4c543eb863a059408b84fb09f235d474183eb091a123c1d8868d004e10cc6eb96870c1e18542228e708867045caa982b71ce22744b4a43eb82ca07940f081d503ba39d218ec31d007e273c1f5954b02ca3b041f992ad16c50fce08b84fb09f22af4560842b157d0fae18e803f2a96059416189cf1bd63b041f983b108aa0faa1f9c165063a00fc4e78b632a963b046f58c5511c6115457e43eb822e37ac5b180f3263a14dc76a431d82ca10cc11a82331ae905962a2831d0da600fc692879f1b22358c0b283eb1b01059601681170b3a0fcc079845502ca205c3d2812f034635ea1f9cd8507e6552cabd8853041636544e88d7f08be5ca21f5c50909f213f4324856b001a14941f5479f863a00fc3cf8d668a8b078418e87350e5a077439d8d690d7e0afc1b78649042e003c423833b2f3209a41358544908f1cd40ee88469ad3078418e873503ba1cec6b382bf06de192418f8217001e211c1734d679a4a1422685c3c70b2914260ea81dd036a1422612c539076a370a18ec31d03aa34940ee81b5057e14264e180430e6a1cb427c8508863b14f469289c300861cd439681d503ba13e410a800b001e06d419e831d0d66142218ec31d13434f541329322863b07540ee81b51386010c39a872d09f214240f0873b2ade0b9c18e826b0b1e258e290866491c735a4751454589fa108a1f9c4fb09f235c46d78d84822f342c08b83f32a9655ec73143f3822e151468583f31cc6394472381631ae215146928d0b1ba6009422a8da50346388c4358e5e87e7045c2a28d2505321cd40ee84f909fa268419e83f3275a14f410a8db5001600340078db3052a55bc75785251bf63b346e38e3f1b2a00f41f580f30346219c75e878511c50fce39a81dd067a268408b8c250da600a40d18d67007e151469289631d9a38fc6ca931501e6082404383f3275e226a6b3c5451a4a058c71f931510d63bb2612c73503ba0cf408b8dc712c70a6429f896282cb14cc0b249a1822e151414c8e9d0c4e26842a281171d3a058c6bd879f007d045e2a28d2509f613e46b38daf184a1b4c1568dad09f213ec2a28d251ace36bc61286d3055a3a2c22b8615007e14c408b8e2b041236643e1880d11423a626ccc59f1d31359e6858e47055a374a612c2990a7a151410a800b1b664eb46928db51ace0ab47458d7b1b5a3a1c61280f308ae14e401e8389101a219c7154d67853214f42a28215001636cc9d68d251b6a37746b38d991bbe379c29c8453076a0e2440892771bee14e437d83fd085a373a2a2c545053237cc7418e67055a375c9c186d29bdf37bc10a4df38a8a342c721862705321cec0f08e0706de085c1728df30521381e2a281e503c207540ee89cf1ce937ce39a81dd0679342e2a282991a160a8c1508e071be64ab46eb4e079bf6381c6ce4df38da614ec359827303c21cec18f832305ce09ac9914d0b8a8a37cc1528e671d3a342c7474e07aede3a0a6f9c5451cce3774bb786d29bc31acc29d94090a42149a2a2cde1255a151414e829b1bb9151614c85450a7a) (ReplayFast.packedGroup 6 0x33faa47d08d08be47aaa11c6fb2845522e39887270d7d51d633981492abd0c76290831ca3ab113c8ea5357a6ae31dc17c8aee993f0d3c64f4ba996da2ea41a18b7aa8e3074c0da546989c62ccaa30cd290af6349a1b8c75306e1516e3448948a8b32e5469a834f19b94bee00792faa89f15ec535544da5ce15ec65b492799ae348c4938b068a5b14cc2968388a74b073c0da4dbb854a36ea4d7c457135d0dc6187837093630a8c4d849c186a2270297fc1f725fd144e1fe851296c700b45b14041805201024e3c4e1138d2e4e3ab93a492a3254c4a8486b88be2e4a3bdc02b10d51b86019877a85171b8414552478ea24ca24dcc317137126b615a89ac81c718bc923405380a6038a0f0c21703c1511e2b080a69dc3009cba0497586c23b822fac74f0be91ee61a887b88a27167c4ba44378a2610da046c209011923162e588c4a7471d3c9d1543dab9a38ba9cbc347272d50ce34594caa3832f5410c8c72a37f0c844da8031260e46fc8e0542f8622295aa16c0d30085504e0c5833c870b167c1c253ffa2e245cc8a59111136243929acd03708be440a6d7d53f1b5d2a165428c7705f633c2309c61326b14fae1858ab8a79f33842718b76a7871d443a58cfea78324ac17153b7901a0e22980caeb1856332c9808b76a7630f8c1f2851f275f004c115538f861a0c2c5574b19861a0c2c58c538d99e60d445bd538b8c62559c63d459795e62b6c54f859715d916ee93c85baa6db042c02152f9861612ec97c428b85164dea9accaeb05e62b3a9abc30b05e62b429a6ce7f07fa369a9a5c6272e05374e6e98214a68f1d84360534587fa3d4297cc30b25f22b9a9a1c289066d1a5e38a897709dd19063a386410d2d4cf6b1388a2815f02bc60e48f191e25e2a99bd2f3137a0d3c657c341195d4cb626d8ce0a63f07dc57552ef89be4bba98ec97703294c562c193188e4b03043924efd9eea3bf41f78f069eeb0ff41f88f74847f51d411f5309969a30a41a78c42a603047473152f78212209a11fd2f7047d4be61a09010a5ef136c26e8b98a5e3137c2708b84a5df1d2c9c795c2a35b1d2c8d68502a5d35b240de52dd89be136467952d78c4e57c2427c84f014d23fe1a488fea58b1d7438952c181260f9295fcd6d0455456e72686fb22b51c963688724a577129c27652a78c425022951c2ff061a228a94fc6db014d4a661858586a52304cc09a801ea5074a0c7af823121794a0e11b82331e410e1629b83850b7949ce10b822903c309e40f05269ab4a521ca44525d895613b24b4c1f512d145fe8bf8ae9061a2c0292bd66329e549560eb809512554936224884aa48f0cd40858296a48b0cf40c58db326f548fe2259488a42b03043925213a51e47f2908c0ef027148369df8cd6a3fb086473b49c5af3a27128edd70923b60bfc1838af6a3b7472c4514ea39d4633c2343c6870ac93b063438ec0a3970c441868ab6a3930d9402151c580221c3a5d5c4c51755470617282e705620c8a8dfc92b064146e628b85210cbd26be01289aea36f3e4c2298f7ea31f0c441858b82a2ff0c441858cd0a2af126461551458d16123a861c68b02b6430a864d2932495430e17282b12b49425e7b083b9234d422685f8f61046a469a841c4ef12ee13da839d15107fa3f62815cd09170e138c80cd33f1995404625d8a96a00b015c4ab4ffd8932335a7fcc58719953fb634482e29f3f3064adf4f9d8d120b9a5b9c45f16e53df637286e1131d3dee30f92689ee71d3c34e4f719e7e0ed48934f67ab7229fc0928a989ecb212c3ea4dfb9bf645c27aac7390e561b0a791c7311e453d167a883b522b13ca627196429e4716ac344415d8026057278fc62925c53c66ad196c716413c4e31092c093a31d8c4e84f11807e0eb2782c01901a53c066b682269317262c60c4efbacde0ee47fc4eed8d020c541944eeb8eb618aa76dc1e104593b6616b80a682ab1e0c0aa4ed599da131c66b4abf88b62afa767cabf08be476a427c84f0d0e14aa766c1c700f53b1e22f90149d8b124cb89848c9d830e7c2b2498783f6261c38f8ece9d7b10540664eb99466295c9d389e09d5f131426d8cf89d4b07dc4f04ea3974e56646a54ea1802225aa6fdcdfb1f0d3a7e80c8f009d3b42641dc8f1a9d33115422f900c9d1f18a4745c10925c53a1e7d384531f3d3a0e1f8907c9cf33e941f78f9c9ceb116c22f91769ce7116482d4e719a96138c5d34e6789b62ec2731ce631e320ed48394e6387720ecc78846898d121a142954e5f8b52029a72bd2572675395635286af014d057600c815c9ca71aa435d80a69ca324b46f94e4d9e860ed48a24e479dee0ed47ed4e43a296466c349919e9c7f10249494e2baae604ba6eed1b907720ecc7b54017802e3772713d6052021388eb4d8fe49c1f477422991f488f7038c23d83cc9c0f37cc39883289bff1584bf54d719ec235c48d34dfb82ce423a6fbcf5b02ce419a03cc07909dd37ce32d8deb8eb61c3a6f3c7310e4e1b0240cc4fd103213b26efc463091d24de318810f126d37768c083b91ea9375e310852a9ba7003c6d9446b8206007a234c85b10ae210c424846908d61c7c0e284a09b9f373c6e989db024a275a6e9c11f024627da6e7c9e914520474501411183b2077c0884dc7aade0a440a9858c9b8724a4243458d82fa0b942aa858c9b6f0a6414944819252)))) (q (q (ReplayFast.packedGroup 6 0x1b4e30590cd0ec21b4c720868105721b0263ac2791ae608d473d481d8c2a20721cec39d07461232369d0cd0c163e446f387610d8a09ac8ba86131d8a182c866826d1c0e31f41328415077a1b4c63e93bf06864bd463346d38da64c243a582f900ce31d2984c2f914651b4e5768a9f15963bc479583f70da54bd610692f4991701a40fd938926750bd66708c8b05ea2c428bac60b219a3e441358e072c4e3e8481fc58719c11bfe37f917d0dfa45d27d0d68b2cc61becb504f9184d60ae47c8860b1de23cac1fe861298cf541418582f918cd31d65ab8c749f23182c2f792ad1e8b598cb5096271de256fc29b808724fe21cc43c922f0f1a533c6c4903e9e5b3e441198f2c9af335e46c986fb1b1d3b1e2048c189cc30ff47304e759d8e3e82723ce4707fa3d1228ec51d261139ce73a8e7320c14d169a28ef691f323e45ad8a8705fa2e0ab3ac4df235939860158e60812302441f450cd8c1659d424990ccaceb09ac80896750c16589c1d885ef2cc63bc4adf8537005649fcb4dd279070d49560ef9254ad2f114c7ac5695ad2a0fec1fe9174ad2b3f9c1fc8fe2ad1745ec85b82351ea55a0e98c89772da159f696d953f258159e63a88b56aceb2184aaa848eacdf00ccb91566b85460ab481f56678e621592855c1fb03e2275a56bcad7215545ae8b59168a5eb4bd49bd8289067a007c0eb81d900ad4046808860b2cce0994b37948704d659ac8d7917ea023599c13294870c1617bcb149010ace3004cbb5566f8ec25e44967862b24e559aeb33860b079a59a61329486accf182c86656639ea242d411a9178acbf24b498c565b9c823042b29cb9119ae0d046595649ad7e2bbc1888cf0ac8718a4222542fac860c2ca17564393c20c344f8563f96322bb2afbcd99062212ea2ddc5370b760e22808cf4b22e23f8428990e4897712ec8088af906822b9a6ccd65b1b3153ee00a95f698fb53ec63e563d85f62b3ab1dc1e1257d385602a8e14ac6f172c4b3562d8742015a45cc8b928bd589e4128ef1268a0ff411a90b4896b12d4021561f8c3e14aaad8c68905c93856aaa83a71c2a157c172405385c2014c16f50cdad1656c48668f249f6b17ac7da55b1846608c47c250cd846e08c48664fb581a2097a778d5b11de208dc1188fb4992332443ea4c8985f2322275ecebd07995816425886119223d92afdcf07046e4072afbc013032a35b2af9c68905c157aeaf892deabcf14cc29b9178abcb009c0168f0cabc7358c6fe55d5ab6a170aadfd0e71e5e08d484f55b19fca3bdc11a8faa929f253c3ad865b1061560ea9f946f09dd4e5603381f32729070e0e18966aabf1714b3f4c11aabe304455b82f31565304618582f91821522e6b693d4a71b4f5400a973e8b87482c2e196da93271aac350899296035c2458083071571264e0b2862113254d562ab8590a37f041c14a4ad7ae120c1c56b4cc9868a0d44664512fa6aa06f21c7c7f519b10df60b1838f01ce0df278fcb6f2b7e15ec6cc4bab89ba136c5d54d99ab06329c1a48cfe99d7588c6cc8336924f01dc9c68c2e8a3b5754669835116e90df60b182e9260e0df41908323237e430c14c82b1057a1ca439887390e1e39b403e83b125f6016478f884b1b42249c34f94e3005a0e2440b87a50a3a04bc0cb84f723ed147607880f3225d0df60188075008a011c025930725f601f40b182e900b239b4b6d8da106fa522c12f82710c1a4c6428e82bd1e3e212c2c38ceb19e656c4577438f86ce0c84073873d06d201f413883c9071d099e3408266abc3196ca458df284cf24ec1334d099a12332c1a78b86abaf33442bd8cce9c3b32ec6708341173136e624c8cca975338745d48db919e557561a6834b1719574667e84c919e9573624c8cccab7f2dbc2bd965a9c3b38745d455bd8192148aadcc02f036606c447155b5891238baad6cce717c233dc9ed8ca6ab531224b6d46bf8d7e18a44c7426784ce0592ad0c12502462a2a101c20318562d3c1a78c4ea8f307dca3c92ae8407080c670835116ed080e1a58202ab07596c5c15135a116479c5b19134a74b075c9d244bd8dbe12f2791c7391e4542ae85588a2aaf35cf4247536d852a57d43485369805a4da2083c10726d9327617c8c9c9d833b044964ecf81de04f255fcabf1d9d457e34086be9fbb0ff47d9490f8e7a1cbc36043eda2be243c1f68fdca1570c448554e799cf23a0e1fe8e8284cf088c1335543aa8655e2abec5470c2e267aabdce5f07c54e2e9c59488896b12d497b557995760c2c61551c9a412189c085c10b020e472414855739cbe0fa256bc2ed15ad557e18282ff05da2b2a2d4c5a70b52075475a55538eb61b0261ecc2f06162af25c4cafd187a04745c4554b80624e049dc853f0d89550e18282ff15d54a7e3af929eaa7b57d43104e5f8b4e397aa97c499185d54862d385a91ca5111e2528446aa2307fc9b253eb82de07dcaf345e99b0e4fac61441e78bd249040f34eeb9dd60c6aa7fc709291553f63158edaa9cb0bfc1828aeea1570bec5594fa99f520ff4855540b8afe15f467d4e0da816383422d91f0a42f1024a729216a9f70c2c1798ad8a9e7582c1f383e50dc63952807d00f0346422aa6dd2e31095532e27581bc99230c4417c8c909b77117c6dd54ad8952112aa52c48f293f49b4bb994889dbf3b8c76f54958a3e14642c84ec39d86) (q (ReplayFast.packedGroup 6 0x15a9bcd5b926f15e2e495942d05cd599e3048e5eac27294c2648a589e533ca4b09532d8e1e599c8085287a50e3fca96ecf87219e08d48f44eef80563bba0aace2f02a93abe2648eaf19d92eae96e932d19ad27364e684df17553a960fd8ea49b675e2c6d950a9a04a0a94854502385460ab481152879df208d47d64c5198b24e546284ecd9d9a4a1abe9c4e309c229b2be8ca0109be2822be7c655131d5f363a38700927b089449e4bab939a131c67c49c7938e2eaaa23c2292d7a1ba4a2357cb814e159436f4c4faf96311426d8c4eaf97136426f8c5c9aeb12ec0338a468223097c0888d74ae4332bc04a4d45898e137c6a252178782485a9ccc7552731179e2f39720adb3182cb4f529f86c64a7aaa0c4c3183152d63aa940ea66f0dac99b4dc78c4e371a6e9d4b51ba5383e29e8e0e88f7056423d40058a7200128e2c75b23893b56b6c8ed497572eacaa051bb8b8e17243e147eb850e1a24172893b0fd5409e82b91bb0466409a9f5c75127d518061888600adfb075c0ef96fcaf8f19a40d481a71f315f167c0823723755f0e4ab81ba8cd3414c8a681a51fb10a3e081828e8c5f49b4247428f8cd218bc14757c1a4aa0b8abdfc58719e15eee1de8716a15707dc8555583ab062afa802d201240e40140dd57b98a421a14af857b7802608b2bd9c201225d5ec62c38cdeaa171ca4a8557af83f6288265fc3bf0825179665f8ba719e21794694538fa71e2f82bd6c4e12f895e962f58422af43452c8b982a3222144367a984531e913bfe77f84531e114336866910caf3b0a4ca098290af330324138410180660402b2bd17322960ab482c564580ce4ff2523d6572c8a291c1a08a08af2f2ccc549834f15e95e3e2e585cd154902560c28094ae8b00341f4551ba4161c5cba2428b851633ac112852aaa2b003ca8a85212a355e365f1941919d1553e007954e896b11d423984b4af170d941474d119a1e15ec6885125876a4492a7dd4fb04555dfe02780d2aeeb002c9c0576d826a24a4b864e71929632ba733c72124c53326bb3919f21220a8489d4bb1840225625b8ccc917620d1c5b84cbb9ce213747334b9999762e62bb3d767055a0a9488d5767a0920a8c8335759888a212a782c00d04291a663a88698934b26940808f05027d09061938240aea7052cb4e574dae1a27529e7c561090d307e60f8c2906822d32978d2f1279d5cde6178ca3068a2deaa16cd6d05aa50b2b6bc927015e18b455f555188b641baa84d73708454b46aa892d101fe0b9a657c1d903a206d264fc41107992d26560813d1256040c1734ae7aa7e54241f449bd85a20b4cb6b891d0085246e4de8caf193e0c941a489bc91e35e3419f834d15cd02be0578b49123623c2ba2d487044e5af40268412815f246c0578b4897332e641a38b6a92f70cdc0eb897a952b2cd42718a9490db17344364cbb86a20d1465d57418ea21d2c3aa8d52819f032c067573998562ddc1a28ca096d30cfc5b4572f84d20c8a083c1070e855ca6665834b170d528ea518320ae470d8c130953cae430e8c3434e7b9aba39eab8ac4a900855c461b3825705aa5c360d981b100855c0618b8492a7b75694b31924e958300345604cb999722e5c1a48d3699c733b45ec8ca327b6338ab7ec09512515bce0438ee0addb2bdc59a834f15295b9e7c09027046a46eab55d6ab04e11fe63fc8356adbb2af44c48c2ea0d341a48cc462f8c5e51bab6cc4d9098a336ab6bc043066a46fa3d6cba516f6280c3d68b9aada724ac173564388e2590ab68c6db2f5d5b2e0d190169d831ccc76056c59f6a09c2ab3cd7504e14bb603387d4a3ab18a497651d1a3aa4742657ccaf19a50ace159807e99835b5c679833f1981475622c91d495fb2bf40338a5ca0d311648cf4ab5956a2b1c1a18ab68c5b54fcb1c937b066e18b4ab34ed39da641a2b5fc57b0bf15aee2bd925aa65b136499654f183125ce26bdc58719dd17d62bd85f481c753c4071428985160a246bd54a7a94e108a423c6dd108d5aae7da8422ad3f0f1ca9640e384523c0407181e0ad37028406e568b989e2d3c1a48c20acc758e4a9f8c7aac7f0f2463755bfaa7e13d2637d50506f92f465e8821918dd542e39887390e7a213a085c10b05255416134807ca94f3ed490587169b0336046fe502b9a1240aa8e6c3f107fa47329c4c30d15294c260ad868b096a522258ccb1919ce0c44b1f52f5ad3616f26cec22903c21b7410b82790452089c78081e1002600546ce51df86864efa8ddd1df08be114c8424f6da3763db2793c233046e3c9a74cc6df09813a1e74c8e86a0070fbc80150ed8b3e1674876527b87c2007a8bac75124f61d4434a50cda19a0aac14f9040a19b41bc14e9122a07f0f6c2775011925a1c3a4bdd509066e07644bd4fa182061a425adc2f916b526be3498531135d3e463138e409e8b37741fe8efa9d8b0d94a53957a87530e9c1d484978a3e542a21dc43b092d31d600a80d3020d1b4e866860b18ea1a0472087610d821b4c7624c7598ea1b4c1358c1098eb1b4c30590cd18ea1a0472087610d823b160be81532ade4d2c750c5db09f939ee206804298eb31d4305962698eb433430586d30bde404463a85db1cf61a8c32992ad09fa0a447a24c758c1643343b086d304d618142f78c75207e3e8429f92ad1ba63d122edc5db0bba3a8273dcde72631) (ReplayFast.packedGroup 6 0x56e201fc0572fbe381c0d98073036204cc09a8bb10846033c60e83cd081200fa60ec4eb00ae5f7c70381b300e60ef42478f77026a04cc21180cf0986044c60e96550586559c6f68953042e1cec0a188610b0e30cc412969d1c8f2bdc2bd8af498673ff48868c3300ce357e2c38aea9867161c75c4c1dafbe233c1384bb1836606c42758133026a015c7038955082e0f8c01f848f026a0b0cb7e8952807f0f3410f803f012a007a039c493083a109c073807322fe59ec8d78409128101cea05916e80e307fc039807112b1254e38a970d24063a922cbc4992d3a165c57548cf8e2e233a418c7291061015e29e805682a33074bd78c3308a230c202bc60b00ae039c9d694772df201f202bc60b02a22ec402b41519c8e182c9c0800b001a003c4a981511763155c913495383b6532cbca895283b7076ca3849538c1638fc35997df0ca61a840de87090e1648fc26193a52996029cab9893b27aa05f4bce93ee82a305443ad8831274a32bca65860b12a60f1c2a293f492a71d6c36194c32bba37acab98953082610720a8c1bd09864e9465794cb0c163ad42c7831d2bb60fa42aa844b0826121c247884b084609a44a091db1ff9015e72393a52996182c37581970532083402b82b92c720ac4bef81511d6a163c99195b10aaa2184243848f03a745cc8b18d5f20b10546a6580572c724e946f996f9129e1cc40a840578c16015c99185591ca1015e0de93a5195e182c02b8bb112ae256492581d321c60b1488794a30b1d443eb7c8426a1c71c2c384865b0c3e163a723c60b032e4ab401993832ede0adcbef871509864ffc69885910a8a1654a4a95f30aae4d744a7848d1b864f447238acd26ae0e0c3094e479c8e3d4c88b917d22a63fa4c0390ea9c8f391c2299149221a3f7c8b4910f21c6601e01383fd1b99391e7fe8e472b995be64a98df2a7ff182c95693832ede0adc38a97df053200cc1e3894f1d6a4c8c18e95f326ba2184b7c93feac3f1c2c38486212c3d601613293d4aeb3565cbac542da85a3c029f7d1e922c24fbc7fe4dd792c614fc6eb54039442500c4f05803914633c40918af6b0035f8402157ff8e2a1c4c4b1853f12595ff61618714aff700cc09e57f9811210d2bfad7f511c1387e35a8e1eafef5344bfad42108592fde2e585cd17ed26f697191d0821726f408541298a36145c0944d5f805a14e46af57f38782109a97bc4a725ed5f6e05a97daafe309b403e43d187a24ed2a33c57b2dc926fe3a59467137d4ece42e81c9276538ae30b80f11c555fa6a3994678392519ab8ac30b06e9596e244930ca7531d242db9490a61b0c5c748488b9116201c3cc8835261a037a9d1c75527524e8a9b9c1f726e605b29b0d361045558061fe8434abdf0b84313852aabbf4934b2454858c2622ecaa153c592a637aa98fc59f048d483e8078b50a3d3596c8ed51359eaa576a21ac02b086a505a87fc30529093e160fe931e9b8719fc6e146b98aae0efc9e246078d72181c2ca441f8c7e577cace441d883a09b420f4dff8c16342a6b1cd631b0135a6152920e9a5b35b46ff4b69a4163c040eb96da8307124caf7848e803b0ac400e82690642492c0c48175274a32bc0de84c32a22098c0ff82e904da083410789591a5a22040c197e9042e521c1128413202224b43a285ab0a5658542148d69093213fcad6885716d215ec8e64d69893213fc6508cdb2c02215a0c1c1832526105c87f4d2da5d200722f2c3fd250d0a2e2498f84803b0ac407480e504c600746b4831305d209b4106828b0e2a5ad42619135077a521c84184ef0e520b9c92a84a5109634b42f295470af635ea89ac715079a123c277815b2e2a52225b4d28f17be39dc672428b803a0ec414583bd09ee403c11f9134851708346b4831304da0a2c27b8b69047e3b4c7f8920c803b09a413182e906420ac400e90ff84da1244a05919b23d2523c87f401d803a521cad257ef9ec60ee48d456158e525852bf5c1ff037604cc09a80c2afd33c8c173548d8b6e47b437e91e4a01f5fa4a46900eafd3419c7f781a523315f9e39194b0908f1d6caee88471bd524a61d0892901895f8623a8e8aad172e64b45540987fa3d82996cef507fa3cfa93cd5dd265948fe3588e3f863a5022061c0c32e1934b6b738ffc830706240c192051c7e149491f4cc78b4246341568e78983f168422f8e7897531b146638666875b214c1d64b698e2a2ea248ecc1f24f20d2c5b444b7a6563dca049c093096e247263bcd2d05fe0bb463b57298dba37aa729c6bb0d52104c72980932fc13c7e25784ee9c1b5ca461d4ba99e3e38345d457e58b3e47bab9ecf3b076a4462688d4e91a213ddeb9e926c9edf1c2c384891c9aa33ddc2298f6e89a313446a85149a292114c8a957e39e4208cc7a150d181260f9a25bc4b707d13c9e7938f8b046243424b1c51712c55f8625b9572ac4b1b6c25f538ba71649b298ed78726393b6612c8ed8aa17542c243554d854a46a2960cf93055a3c6a93cd62516e947be29a85c124f2494a256c4ad258142ee8d08f5d046a42ea8c6c92f23191dde29c8776a02f47bc80e83f9202d47be1fe83fb23dd4736aa69003a39a400abeec4991869575e0ea8594a817161c89bd40b2bad43fe87f91eb136244da85cd19b1eb608d485c4ea58e6e1c3a675c1fd1d490a2e19b81d903ae48f41078ceb0516))) (q (ReplayFast.packedGroup 6 0x4f64aae806d1496332c20b8147a74633520a2cb2f1c3a1c5426192e71152218c4048859250a215c3f6885b11321ea40a296e115160d0456f4145a5ce2cbc70e87150986594c6508b7715d605dc08f81ab0c025134b3d884d2dee4dcc9ec871f19b2051c0a2806524da36d4a4945d7871e037e06f92e6871f2cbc70e8b770eb632841a28c2b0cb61a5a06fcb77194217d41368a4b0ea20d1461581f104ca2f5405a90ad1996105466a85d701be06a4281885710ba4a3c3cb888701c2085c8e08231046a430c1c750ad8ea201aca3240df816a037c3cb885d26be2baa337d4412aa917d665b87510d1a25cc5bb8b2f289a42b486e8aeb2cf64d7c2fa885b10ae14d444c882f1ee619bc33687730b3a594c9ba93d9039201b49e68ccb082e335286ed0ad0c6a1a34a268cb712e62cbc70e8a4b0e2a130caae8b1d0b8e172429a87730c72594a856c68d289a1a34575967b2d9d4186545830b09312cbe597962116ed2cbe1a78b2ea0b34b3cbc894fca0a3495479182e49a4b117c692500988be0ec46924fd788a643e27a0c53d078e34c2777c2bd00fd3ae62ca93350da53a961de80549ca31f2471a4e23862a38da700c3871bdb02ac4084c3381d604fa4cbd77527a91e268a18fd707fa1e241d88537132e3d0494b8811004630cc8914789932e3d043c491171bda08dc8a04ded8a7a265c7a08789222e08c4b9690ac936714f49aa48298aae20a24cbc13722751e263c48f41132e26cc8a083b5225224c489d49b3932e1e241dc8f40932f450c4cb976f228214bc3c48f41004e26cc94b881122463f5c619c0ab21b926ce1fe8fd6932f448c82891431fae0ff40d18537086a021c86e49318a7a155c1e195328f1358fc89d40ab810e1f2c3c49277298a02ac1a4842c91c3167c2ce90fa91630ee48f54827870e4a5c77747f99fee3f14784901f1fae3fec19387f924e11e36016802b1f4d1cee81094f7221506fe7ea886b1f4906e6ab98019104d01c61b182010e7500fe01f807300e222c40dc969522c213ac384870b2caa14fc9a680a7070250a40df41b980e606e47f381970f1a205c3c788e121d11e360398057037245e4038803f01ee52e47a841b980e6015caf386eb032e06e47f2802b2fee439a0dcc07300ae579c038803f0dd652e43c68ef71c4606e47de478d8dd6065c01589310b82266c43c83b90f1a23847974931832e1664b56859f1e5e0ee421a8081255a532c1f448b180e645c429b88b09253108c0f283e680e3015c039807122e2538c458d2751fc21bac0cb97f521c90a460448eb12842505a038c0571062554c24780710e5e00fc1488183039e077c0ac93a5073e00cc4984291807e01cc1488783116224a44add0cd12a759acb0b9060925300fc038875d00ae01cc38a88312aa6228c26197df00ae455ca6a97dc916300cc632429180ae20c4aa98493091e48ec1de8f7680e3015c418955300e21c3c36b86dd00e600fc14889291162124a494d7a1132e595a458c48f077a3802148c07100ae20c4aa98715098601cc01f97df22ae458493a94a504870ef424940718e1e090cbef8715098601cc36c923b007e07fc1cf83e922c2015c41895530dba1b5c14891572f42124c247826326c63b0410896fd00e231940c1407180e224a21cfcac12635090e38786d924765774039803f2fbe015c121839f042a5d148b0439f8a2e45841f4839f136a4d8c4a942438e1e1b7436b82910db220c4aa98715098657748ab97a10926123c121851711624d8c13888cf826e1b4a458c265294e0e7e45897b707d1090e38786d920223b041cf821526c65d14467407380e600fcbef8c1083bb10241e641d3aa12109a039c03f2fbe476c02b875b0d021b040398709255a06f2039c0570eb61a0436086530cb2497c1b3803f014e24ec4a195d300e6316c0e98e372ade0054b4941d385b25f0401993a480e705f472093a5006626ca01fd7df00ae381c01f807309d6074c16281dd048659ec430964924da5b5424d83fd2012115434f424383ba00fc0e98197048644448b89059229600b47f08dcd21c9090e93a81dd80e600fc0e982c50e121c2c32b820f09d6130c02b8e0705325f7c37581970926123c1d8926d10c237b461981e103ba3b6c939852b002a09244ad8599104e3a9475c8e5120e60c9c1ab8243245e1fda75ccffd22ce45ac29785c110e621e49178815245a0e1a752d0e91f7a5a947974e51a22a0ff47e34ded807e076a619c07300ae381c247803f03a60b14384870b041a30cc4ad80a708e60442619c0571c0e5f7c2478493007e083409b89298da609c40ff931b125225624a9c6d304e1074e03984eb2c72254c15c803f00ae381c4188c33007e0a64375819703a530ce9d2818292a701cc2759639007e015c70397df10c2592415c884b09260ef4abc4073837a00febfe803f0a3e146403992ad2cbd165e0738c1c80e704d40998597003e015cbef8e07036601cc01f81b109d61b6428c851f0586577480885ab23f20f9420b96aa8b2f015cbef8e07007e06c4a0a86d90a3e13ac261811305860adcaee88310b565e4c1ef89530846050c13195f110c2165a01fc1b3036204d402b8e072fbe00fc136961104ca4d7460e86d3042e59a413c8f012912123c8d783cd22fe49d47fc4c1dab722ec609b821e807f015c70397df00e600fc07383c9043e) (q (ReplayFast.packedGroup 6 0xafc15e872500061bec29a82b11cf23694288860f0c2e18542e08f97208a411c4398879011200ac91a881507b20e1c24a8445209211c409b90431e170ed47854da5857a39e400182bf0e4a0ac414c8da5208a3b2c81a4da59b4a0af473c8003057e1c9415882992c7e40de8248ecb206d369615e8e79057e1c9429a80030df616742e08879102a0ac46d28f0b01ee4124b6c904c9b4b0a6429a86fb1cf216742e0887710fa192c3468879102a082c76587730a823692820c53d0a4d369673c86fb0a6a41044138da507622ef2820d02f206a185c10586fb0a6a1674758877310ee21f42b7864a9d971bec29a859f085a21cc3ded22f0fb21ef26d2d04d20f640e41938da48f7b185c765400380064e7415e80030792419a001c2bd1f3640cc7878023057e1c9415890410c2e0a6423f80030656021c29a83fd242a1ef47705215877248523dec0d9010e14d41fe859f00464a5c4cd8435221e203437981ad245e0a069338e3481f35c743e14003857a3e6c7878023057e1c9415890410c2e376429a829907fa11fc00180f71142209c8359431076a24c48314003901a205c3ec878f0502001c07a800301f2505c06b80d90f79485683596d920cd480e11a8f0aa3ff193c9ad889aa3f3039c4da51eb85aa3c028e0c1c510b24a140d55177831206d28b9d35f10b622643a893a70ce65934a404d459a8a27228b5cc81059232b28b2c5cd04a9458e14c807e919b1d3c4665143862a05f20ccc75d0d2d03b649687128073021c29b859f033a0664011899b221e4a5c7708749101a035c9178e350b9a17f444481cb01da00e4433514181e2185caba513b89d658e2894c605084d41be0b38a809a5b547427b870b0e12547c05349118a6e244239ec73d1a591a16342962e9a8b13646a24e0f8a7e383a23ec4db20dd0b4e39c82d2809b013423e407385d201ca065c0cb2dd1062e0c593428677063c19d51239aaa215c94784c710ba22143aa85cd0bfa221c05a82350d05445e0fd94b4932714ec4c95111a71a4b7a133c36704cd371e29d8dc6a21f14dc97a510d86ca491284ec75d2d05426e1b592f892db1d2c4b64719860a1c62848c26b2e452b9e91e8ae6a0ff1224aea4c9199222a1283bc47329f1132636784c9093d1eee42b928f10c60d843dd825502864fda837c1f72821416e9d99472818b05640624fe399fa138c5c04669af8e19a47f181a320b540f6aa1967b1dda184a3cdc0e10f36269a816c31904e13e9e0fd93f308311d367d387570e9a34d27d3ccdd0e923382392d091213a1c941fe8fa69e3b0ef4204841c8e4b444409b8f1d213a14dc886903d0e4a40b411a909b0a7a16447d3855720ee0ed43c6906e8e4b04dc78e910d22220e3c84d80f7101a48d410b872520ee3a9483f8fa68e4b427429b83b5252e204493b880d246648bc2cf854724e253044cf86751f4e443c71a92d50be61c942165111826e3c7484e853707620f1c1de9297213641dc40688110a8e00f4917923324ee0e641cb82351f4e40f4289899f1c6a17cc33a92150d9a10b283fc403081241fc1f893a0a21b445c84e91111e3a17bc11a852f205a59a483b83b722194446136911100f9445e305909a8b53599c2d4478d8f1a0ff4700511187924242887c59f0f1a4bd2886d03d1f4e1e342cf83fd25e9438e01e876d298113ee2ef84fa956b56eca9184130e625caa478c8f11569385e2318e169f7f1894bf04e218416540a066c0cd05c138760ab82de9b6736cc8ff91769b6747fc2299164996b32d419b4c9da6463ad4af94b359b66327459a4db386220bec56c4cb7a2421be488e46ff8dfe454c8a686f922a132d61b281cd03b2061c08047e380561f8a659c1a708b60e2e016812f25720e2a658c155089132ae9a994cc979b4cfc527428f830e0a3c19b4b978c2a25f25aec5390c9d13e67f58ff71fe63f24abe8fbe821713e40854b2f8b3e4a2493f49459f8e09fc7ef48af89b23b722fac5f506160c4465345f595ca0c3456d44e589ca4e7a2ebcb232ade57c21e9c2872f710e3e29e8d30861f092411542d38e520b4c6d9417f8ec60c5c71041458c2a05fa06fcb9701be0d042eb40df95be05141748b9701be2d741908149071e0d043ac93751965037e2fa8145062a4b9c06f830f172e0d04457814505d22514520826d196e0f4c20b8cb0928b019ca1581a709310c3e5cb80df068217d40a2831525ce0ba465588af00da50ac08f965281bf17d40a2831501bd051687192e7115e2e5c0a286352ca658ac1878b5c915f1d4c2eb430fa1c659ec5cb8b2f1c3a17d4b29811f25ce197431a81eb06ce175c1a087532ca2540465b8cb50eba2514345926d02b6555405381e5050a1b6c6f197952a1505165cb85d706822cbc70e87150986438c9738145148232841878753172e07ac0338375100e217c3cc937f196e09944058bcc828b09b413190e3196e4b9c650830f0ea62e5c0f58bcd06ea200c3ff87e7251e22bc0a28b5ca1f3196c9e28e06a1c72e5c1c781eb2ca61d64994886310125c525cbcb2f1c3a438c5cb8b4f0be9438e545898916ed43763c98a8aa1875be4af04b6b8986140a5a7c65b0c031d6c34b45f5ae7217d45b5833f169d17d61a0834b184105167c28b2f1c3a1a5c3ad871509864b9c454885b11321d7465b87452ca60514174944d09323dcc5bb8aeb0e46) (ReplayFast.packedGroup 6 0x25d47e941cb85620afc3c481bf0082000c14c81cb0663117c37d8ef5265a2462126cd7d0039072e0df82b1057e1e24001845f004a0a641dc853507121bec8ff881124ee1944288857b2e2d06fe15882bf0f1201040019121223e3cec0df81cb0ade18dc22f83b9004a448429a8389101a267c86b41cb8532117c1dc80250a6a0e24409887d0c9a143429685ef0b6e518418c920c837f000c02082b11e76009415f8789224214d488f829908be0ee41c48651101a1a34919911b09260ef488c8ddf298102ee15882bf0f12000c38a80bb224232dc88e845d07f234aa05dc2b1057e1e2405d86fd0df644f205dc2b100060afc3c480bb057a072c89e81a707f606fa0e5c3f907fa3f4205dc2bf0e2a0ac43c48003017644f437d845f1a5502ee15882bf0f121c54001845d0dfa34aa045c44700325c9a01bcb63034207ac3ec8d6902ee315430b80f10416117c01680bb0662167c3e18037109a150c4804037806e022c3b440bb8ce60d7c0a480f1041600b43f887f30fde1f9c44c81cb10de3564ac080bb0a8617c42cd824d0bb11c160bb8705115a1e044558867006e072a727c46308e253048934e338fb235a243bc327011e4c7a054d253102621f440b87a5101a1f6422f80f10c2e31546b48877299a2dcc5ae91a70e8e07ac37c80a9270a38ca43bc45f10ed37d630b8fcc814b3734882405b8f4a1e3c093800900b602926d2c1a3200e407c78480f7101a204491792771c9e3f126b7d12103463f52697cd2f034e06947f94d2fad964682637c45f232d1e3629b878c981f097c138489f840206d2428d74714fd2136bab889f2b0120de3aa8984904f59fc391884c89f3117c22d91e68967069c0d1901a84bb1bec29a8c0e8083010409b8031057e0af427c80e71096087c1be8075136a4bec1bb825d09665d6c1f444f9904e20dc42882b11fea000c15f8c6f0fb636841d884f9101a3492428c837026e467400182b100b204dc413883710a243bc00180f1000600a4450880d10ce00d493e48518052448486b83fd11421dec96197e5101a205c0ce8e6b245e1e3c3f98e352fb609ea41bc827026e000c158829910a214d437d883713623f3c01481a3184f0ff4bfb48378df625ec41b8fba92f71bec4bac3fd12333e5428891ee90a304dc8808827026e000c158829910a23f5407883272ef21f7c40a900918dd214689c883b834600a40788617064e4aa40974827856204dc0188003057e0a643c4820b01e2209c41d910b20420c9c01481a3025e1e7491787d92f024b5241dc0f110763f1401688a1034634ba41dd01501e200a40d194cf287204ba413cff7235643d401483fd1142021c40688170ed21e3c01a883b04f5010609b800305620afc15e8299104e010241bc617005a10e41d88c6e8fbb44b47ea808903460fc43f14041928200b441b853924a6203440b8813102248bc3ec92350f4a1e3c43e927712323fbc88d919d231243bca689517008254a407886172ef2173ca6690ed23de49fc0448851065a07b409686730e921f744ba4919a4a6204c43e88170f1e1e9440687d9005a21dc7e78d6f21b521de29c80f10c2e514a41bc789233e440c8f69015064e4b0a413d431128200b422f97851cea4d64b5b8788903f513c53447cb81ce1f2a3edc0310097012c93047cb876237e46134777831625ea2fbc06b148d10e63bb85f680e35c2c4ff4003857e0af439280030562413c30b807106320df478d8c71213241b434682991d3a09f4b488439212a114c35486bb210e3a7484c85311bea41b4827903b064e0d4c83e8e79258e1f244134353894a59540dc427d8a623692120c249045101c600182bd1f4a0af443b8c7100063a7478d8023057e1c9484c85310562413c30b906d053240ec043832700e20b1c13e89190fbe1f6c406881f0f9617dc1c38241258e08d4bc28e8327c23c74938907480e31c94298802306a617dc1c389072f0a114c7419095210e1294277976500e20c821a9c32120da413c81d83270e4a20343ec8837210e48bc963907d102e1fec1b5835306aa065c0d486eb1b92425248cc7d9123240ea6d2c6fd08b247fa43bc13710ed31c6b6c887780060af48474439af0a5a42001c2bf057a1c9414c853500061bec6d28f0b08720ff4015847f1f2a3e8c2df887910ee205443e83870c960ec43468e630a7a164c73285550aae124c6384e63857e0af4392853508720ff401580030df63e8c2df8879102a0e1c6d29035026e3c747315035857e0af4392853508720ff401580030df63e8c2df8879102a0e1c1d882991e163e546d2948f2b2a03dc78a80e724b2485a7d1c2bf057a1c9414c800308720ff415890371f463c746d24fa39f460afc15e87250532000c37d8f0b087200ac1fe8535026e398c4cd83870b3e204c43e864b0af640e27d1c5ef057e0af4392829900061bec78584391f2a00ac23f83fd1b4a14d429e8fa3070e204c43e864b0d1a0c742c785550aae342c638c72518e2422c25297589f470ec42ca85910d7a4e742ab90709f2b14d4327935b114110e615e82b11f2e369415f872500061bec14c8f950b3e3b2c4d883270f7a0fe474387f71f460d5c25284389e17144415f82bd0e4a14d400186fb0562185c7cb83fd0b8221e440a8615208e183c6d2802b120e0e1c8259049076253e476b8471002a410cb8f8f0a9b4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f401280bb01e20a6405291f529c60ee49b4845523c2442c39d83270b423c7425291bd09da00f437588670fee0d5a052d6d90135022e15880bf0116026c0308003017a009405d80f100820afc15e82992db2538c0528f1d1eda049c6e28fc5203e3fec193859f0a8e3ab4af4860f201a1294a7c8ed709de13b42398019032e1bac49484030ff1049e78e80f103460ff43c6838b086a4a5c71e910921ee1154040880d0a8e43f47189233297e54846ef40bf81360afcb6c8061017a02ec2d08127203e401c1dc80bf1f89049e15f809b2db2538c0308003017a009405d81a31b9a442487d83b92ff1022e0e582bf035e026c03080030082022c0938f1d0b41049ea718f1d1b49022e15f8003017602f403081af03960af4078809b05320094a7180a505d2049c80f83b926d23a1c238808b0b420ef41348ff8824f035401283fd00021e2c3c787a1102e049c0369296814b03c4259815f20360ff405241cb841e0afc0d780411eda026c0308003017a009415882bd05d2093418c83150d761aa40e5841703b6168419681bd2d921bac470899a865b420c5a7823f096641845bb41dba192420c5a7823f20361e3488241cb81d2072c0ed81bd2496130c0c481851b7255cc2d041cb83961684573891b24f2098c6ce41cb9a125ca406f41af84da5a7c04d415f87f232ca05fc97f0f9221da04dc2bf23da02f402082bf01360ec445891b30a7a20a204dc2bd057e0184881878d2029018615f8061233e018415f91ab01360ff47fb409b80c20afc7fb82bf00c202f404d91a901ee203402097ef0006009405d80f105d202fc01d803d2182461490583bd06263fe205fc86721e9026e15f80612db2467a030c0bd000602ec14c80bf0a72026c30b802501e2117c1fe88a11f2a2dcc1c5880d10261bcc3ec887d18aa35a4a66803707720184ac0886727b9026e05f80bd017601040018299233a026c5b19097076a06ba04dd19d10aa3a5c29c861701e2082c0cb819d02be026c8c681cb1e3a1bac8c183b5037d072e8d18025233a3c746e484f32306465424a803d0eea44ca0afc45f0c2e0094078925316e62034409815f0fb221f46b494cd0c9e1d1c38240bf817e3fd20d7c931230502fe14c8003017606bc05e81cb017e047c1968feb076a00da196c9311fdd072e0d785350176000c05e8025057e0af414c833103960cb2198c0f10d1a1af4a188cab02590cb66128fea835f000c22f80bf0a6a02ec00180bd00820a6417481af006e0ee4b0c80a981523c7480141af802e00de29a8617004a10e469296870de61bb44068037101d02fe05f859f035d0976047943a835f14d405d8617000602f4078820b0532117c3b58b6307161e743d183b107720ed43e188910a8253343468bbd2336400c78e9180817f02ec30b8003017a009414c82e908be4ddc1af85350c2e0094078820b08be21ac3b58b6326ee0e2c37986ed0f3a1e843d183b90b621f6428a88911ad219dca6680bf0d3a153444b87e50fda518a05ec0410662097415f8f63000600b414c80bb0c2e11fc22f85391aee03c410582e91e62167c1ca925316e60e2c4068813102207ac91787d90f8621f493b8c551ad2193ca668149065a0cac3798399035e219c93f8e35017a46ec48043998cee1ecc3d787e710d21534166439584ba0cc402083fd1df10076136859500390cc612e80030176010415f8331072a0ff4784439580820afc00180bb04ba0cc479b8395005a373478443958662068c7844331853214d437d845f1362069c779425d80823cd415f80411f26000c22f80bb1ec20a6441d8f06837f00b422f8438834f00a40d18e2a8177010400182b1057e0a640d380bb1e760cc43c440bb85620afc3c481a7037e02ec29e83b1072a1bec303825d073244942ab8591202209b403689f2872b02ec02082b1223624c4b9e425d80d606fe00182b1057e1e240d380bb05320ba40df825d072a24c488d43959c8a117c0128535071220349198567223200f41ca94bf0ba614342a7968708721bcc37680be84bb000c15882bf0f12117c01281a70a6a0e2440681bf102249dc409887d24660a6437d84390a1a0f14a5f8fcb07fa09721e2c29900060ac415f8789034e1bec328868d0176072e29e8557077e164a0dfc2b1000606fc0e581a31f9e0e66b6c80ba83970ac488d82b1057e1e24001845f034e02ec7e483fd078e34020dfc463000600940d380bb0ace0ac415f878905320ba40df911b01761af424741bf8a6a117c0958389102e1e9492886fb0ca210e433894990a2220fc44b8f730b75069e05d856705620afc3c4804100060a6417491211e7e3974012913912623dc4893853908be0e2401e880d246606fc1cc8463034d06fe22f850d0a9e152cb4384390e8e1bbc05f41a785620ba414c8003057e1e2405d85672242010479f8025227224c47b89127007a069c89e8d6f08be009429c8389102e1e94890925126d244c407584470fb9069e22f85390712205c3fd880d24661bf40d383c50ca210e409583590a1a18443a995c7073102ee15882bf0082000c14c80bb037e44fc79f91390f1214c422f889b101a20e440b87a5102621f40e5913124660ee4727843f01d64b8c30795452d0d10fe9b4819721061aec24741cb804a03cc21f92512d1e125437a41bf85620afc3c481bf0df6000c14c81cb08be) (ReplayFast.packedGroup 6 0xab44bd42bf8c4a15aa15ec00302520852158c0030589093600193b88437086c787813720cd086e02c821b07620ed41dc906320ce41ac49897610da6093210dd06d0a6e3e6c1fe9297102249dc40b878f101a48d491980271bb2086c832859d0112545ca9489111d620f6421a80b70b9603643a484d702f21b3c0d687af0f6a20bc424877d10d22214203939308ce53042fe421ba0da14dc7cd83fd252e204493b88170f1e2034919922f004e0f3c10d9025206638d493f827b085a092405a85cd27c21d24a43825520c64a3c93887d6843741b429b8f9b07fa4a5c4089277101a48cc9178dd9040e08d4835823120a631c49c090330016167c71a927f298a10b435c821b0b9a1b443a490630f8648e433a8550852f026c953427d88b21c9213cc3c7084d09761368c9d10c109361d883b9076a41ac4d99062848f102c20e421f84b24f520f1cac7069e2a020edccd719e616dc67741cb86c221b20dfc6050bd906be2f097a4834f11c478e81271bce554ca92415f8b4a0972097c6730d31026e0978279040e057c5d8809b1d2a3b946c58537004e00ec7348dbd2f4638e472c80871b9a02ac0cb81a30ee237c40758033058604fa04dcbb1025e069c04d94c2834f3a6c0df8d7282bf057c6cb872f0e6e1c3c13c836506ce0da46d58da31b8237146cf86fb064e2f420afc12f29c6057c0d381af121e53ac73f41af86c60df20d3c03107fa069c71c8dd11dd23a5495586fb10e65f949178df1299e3a0472c41a787fa00ac1b48363034e38a471e86fb01ce09c42f785bf10f220541c383b1076637e471641a781ce167c13c854907fa00ac103836506ce0da41b182710bde16f4597910f10e6183c1d883b3245e553c6fc81ae82bf00ac09794e30e5e1cdc3878279040e057c0d383fd0396362c6b58d931af215242cf97e513361dcc6b2821f1036183c30a94bd1b05072e1fe802b06ca0d8c0df8e391ba23ba474a86fb2fee266c0cb85f6837f08d413c41a784f23b9411a8d8e82bf538c13c80d5034e057c11a8ee482bf00ac13c83fd046a38e477494231d2904be13c82170e6e1d040f1872f06ce0d8c0af812f043e182ca648dff078e303c35896af0a8a03543878557034e072c0df8e291c4a38f437d8c7c83970d9c1b18e7f1d520ed456641bf87fa14dc13c803b00560d941b3808704f636d4770878501d60ed491781af852e3a14a678e48834f00ac6b58d8f1af214dcb51415f86ce0d8c0af819f80060c6a0afc2791b4e08c46b0412fadb2087a096d4dd2915049e1de848d077a10742078f1d08e211dc1d18127092604b41c0870909da14fc74c412d815a01e439b803f2a49049e7b7952681f31c2438581e0817f1564af540bd88e22d62052c29f2999022e0018649001e55ba030ca8100ce27da02dc37d06ee238a020c0f31b61008605e804100064e04010800f001a5dbc29e93ad00b6363c7838f351ec2021c0308f8d01163e4c960853908be20ec3f18f3f1eea0b4cbb585a90ae238c4052936b1efd022e02d8003275a4e040078021008202f47838f351ec201847c68d8f0115018604383fb08b60e443f187850a1614e491782471f260c94193956f1e7d016eb6c80032986016c3598e3f0d66018202dc05b202602f4bb79785233a44e466491ed1076440202dc0bf0006530c07c805b23d903e60019381001e0b4c05e845f0a72404c05f8003298601049c08021001a433c880919d040e00ec04382ad0fc636c48fb894101e616a471891d280b7000c9c0800f05a614f4359805b2ade26b4b9796812a764b6c27e81d9181d02fe00193ad0a7a4e040058041017a03e4a98913916c602fc4d040f9aa7259a405240bf8d6647b205ed76f01790106bb78041017b5b648474041adb2010205dd317217d02a652d806b00da2792045c53d0d66022c9b3873f1d6a587a045c0030d66530c030c6030c124a9a02dc2d30c4e26b43858709014e24e47bd4041a026068c8ce400380b6018400180bd004a02ec14c853908be02a4020806d2281010614c8003017602f4012806100b602a422f80f100821f7c3d1806d02590106030805b0082026c29e808b0532000c05d80bd004a02a41d8845f0a7203c46b48349025e1e8c44894cd0d1a164c2ab96d92a7102a622f853929bd02961d885910b2a155c35e95388117026c29e80bb00b6185c030820b00060a6429a86fb011617bc052888d112220540df9253076216bc07c40a5853202ec030805b0a6a1bec30b864f00b6117c001408b80b6018405d8299014a167c3de808a814b0a6400180bb00b614d403086fb0136185c22f81bf16ba069c1d8888d0fb231541638fc30d7a0c841358594813702ec02d8061000602f415f829929c6026c05281a301e2117c9b4883b0772441a052c617004a03c480e845f077209f49b48389017e067c40686f7115a38ca04dc0bb00b6185c030804100060a6437d809b014a389c0df409b80c2016c37d82bf29c602ec020800305320ba4093809b0df6185c0df886b01523bea093c06100b61bec05d8617017a000c14c80bf877206fa052c6fb0137068c435408b90e65c5a02dc061000602f405d80f104160afc14c808b013602948fa90210346538c02d83b926d2317c22a91f31c12478202dd021004a473c2d0808900b6205c07b409b81160afc04d82bd037a000c03090210346)) (q (ReplayFast.packedGroup 6 0x307497e44a9895212ca34fc02b0b7314dca87412d84c24d8a020cc111c6e476a01acda1000a01f409682e90eca04dc220803510c2476c1e988bb05d22184aaa92fb2ef638746ed86e129b6592201ac2e90eca001497d807d2dea1b1448f8681255a304414c8b592ef600d434f9547046601047d9444185d259ec30986812de901be03783112c7904b6096800507920d4c138412d800a09c4174820124de1c9c3948745163e00c4a3797f3136a152c4a4871b02ea0624096831105f627745678ad515a62b243bf8a9a825b01bc09682f914762f1c64b836111d904b64f88aaf165a448c598406f99122c3a002c0e703fe0014131826900de4b7c2b88229030a062428f861307d2213a037c00504d201cc63e806f04d2184c2b38269106616dc2fc888910be570a037c00504d220cc0398c7d1e5616dc309400584d207fc4238263000a550c4cb884f00de085428b8519240a1c12037c26303fe002c019822b037a4e94864851f0c410016423826300e607fc13682e9041e0014096932303ae38dc15b92e8800b07fc4aa820d108e098ca43807301aa065c002967b10a657ec22082d905060adc02181bd12b20624261803510ce3e3c883909902ce008c04380a30f0e16e46ee806e90cf09b476f857b0afa45fc20b8b19118a56b2220cdcb0bea110411b8f611e7e0c9c79a4441a34e4994883400583fe255410682e904c60f4c14c8847290e01cc16381970d1a1a0422083b12b6a17b497482b705864f04a71808110ce001411b91dd23ea09fc89f40059e7e3e4c8db800490cf0b1cb008867046e407c7e9827f2015219e77c8eff1e123bcc4d88ef488830ba44aa8263108e521c03984410d8a215695692e8909f3bf411b91cc888307fc2468f77291211040c484b2908f09b40ff884705d214f442791db1d6a327410682b72636516a423c07305d23cac429817d109e077c423485384da3b7cb3d85b72f563b0a427c17d1c824e94426c2b72535211e0ff82e90a36083c29f91e923b6379ca378606907f2c0c1858cd290770dbc30344bb8976426c5ad483384da5ae4136830b05e62b5214bc2970cc5203e6608c2f18460d0c62e47f9917a57e420347f78a424c0a267caa70ff2203c3fc8aa70fee20ec41994e505f22ee45e28681099e3bb2419cbfd0fee20ec41987550ff20ba4bef8b3f0f5e285455390f917ce3b440508bea90671fe44198aa690771fdc3b187f905d2350c6008aa70fee2cfca7282f917722f141648bcf099a09cc4dc4833860a2ee2407c30b17b11fe62c38bd90f5e2854553880f17ce206cb7587f890534a7c7bb481b80d207cc42d885d0f521e5c0b881c907f1203e5f5858717b2203c59f87f90fee161c5ec87630f5e206c600925f17f6131c55397df062e2f140a48a1500ce1d543419479243e02dc0898bf917e64e94b98481b8f5e285455381f30fee1d2c26f850310b621743d4879700ce487c91280e117f22fcc0e48169ae6205a408993a4901f1ebc50a858717b22a9c40780672d35203e55387af142a13840f9879710ba4abc3fcc26b17f91fde3fc8bd904d61fda3fccaa713122ffa3fbcbfd17fe2a9c18887af142a5bac42e888510b622645ff87f18af623343efc7231ee51ebe13187af25322a9a3eecf7709191f5e94c8b068f934a6459047bd86ae2e423dac0a70db616fa3d9cc59173a351a3d7c26904c62f622b2ccf315de07dc4b38cd6852f38fc3ae829689a3351c2688bac81db50942b280ec8f4b05dc19740bb90ea0cbc0bb8ba2808300b41fe80bb2146431c104808708aa01021a9c26b084d026e04d83528f47026c8f547a1813634b200ec09b0039016e04d805a8f3f026c7df44fb813613ea3cec09b1d9d1e3604d92108f17026c6eb478181364bda3bac09b2c3d1dc604d942c8ed7026c82c41b9813606e23a1c09b2fd51d0604d8846875b026c1d6410b8136042a39fc09b16d1030e04d80c28e77026c729473781365f82080c09b02011cbe04d8ed88e5b026c9bc470581364afa37ec09b2bad1bde04d978a8deb026cbe546ef8136511a25ac09b09691afe04d94fa8d73026cbb646918136475233bc09b2e9919d604d93088c9f026cb21464d81365c32314c09b1349041e04d81068c43026c73d461f81363e82308c09b2c75183e04d89928c0f026c8df45fd813655ca2fbc09b2a4117b604d8e8a8bb3026c9b645d38136397a2dfc09b2af516f604d953c8b77026ca7945b181361afa2d7c09b109d16a604d8f108b37026c789459381363b6a2bcc09b1ca915c604d8f008a9b026c6b6454b8136238a2a4c09b10a5133e04d84ce8703026c1c04543813620ca2a0c09b0f3d14b604d87428a2b026c396451181361a42286c09b0c41142e04d861e8213026c08441e5813607920eac09b03a9059604d8164822f026c08b40ef813603ba053c09b014d010e04d804289af026c74744b38136600223fc2730c6a11de08982b084fb116c13e4467a5c6118e04d95f50c51117604d936d003231d221fc345043510e64518c5114510fe60f99404878b07e42e580b7111622f21d4c56112790e8e63e834918cd0e6604d94f501a63b3a1cac2a105461c921c8c06715d50da60f5958486cf59dc2bc97e686cb195c32e852a86c738dcb824357832e0d5c58395a115750d5e08e811f18890a36007828d27810cc620483a8865b) (q (ReplayFast.packedGroup 6 0x196c55d8b0709ba09a4575834b267d2d2e5a5822f13ca25d4586865b15762c1c03f835704360d2c5758b4d84c251b45514b4b96125ca456f4b09969621bc039875b160e2c24b7d8aeb26922c2c262849896132d2c5848abb04d22bac19f93be969725d45868755045e05dc300865b15760d5c583834526812c264f2875b24be21bc5858deb03f62544583845116112cfe455900092eb09ac6af82e9167e09b44f28aeb03f22c1c5a58b1109b6567499f885706864a3c56f8265290a2a8c20a821712e92d2e6af860b20792cfe5758b3f161e59ec9de4b3f8c162bac3b0858705d2550c30986810d8e4d1cbb8848c967b0d5c07b4b2fa01e08ba58dc38d080e2c6a2a8cdd50aa1088e28b851f044657ca314d6090c511c3e38784f68c07180c4334b2d81ce4bea582c07f10de2d9a573c5170a4219f45d445fd80fe07fc3ce45e18bc217742ef93af2c1505766ae85fd01220574021450b8a7a142c2c748bb845e01fc1ab821a875f122419143ab875612241d740bf8d020a0c45d960704c602fc9674ad3835208ba564c0f1054236c201bc2a5006d2ae640d949c82c3138c0b04aa782ee51521ffc3ff045d2686bc8886092d33c8cbe04931879200bc498926a87871ab43858e04809f52f429083c32976013c33b495b8066256a09fc1050c4a04fa4adc00318c923b607c91b8914f06f4990822e8b73073c0ef92070f19157e0be8c10897701fc07b83b58abe2e221d1c49304250e3e03f8da901ed0b762a9912882c307140b088a685530aa415387248427084c7a58da122e2084c7a587db1fc258a429b83fd005616e487282dd1021084e8b88fe10046016410990e5229649d429b8e0085bb02ac8a5421387623d2c1da821311da4552109c213076a0ee48aa935522dd0a5e1d184ba845b156429e858e843f0144c02821f071e0144921855927aa08b416c8261058a01449ea8249043e490c1c780f7052e050c4ad82dd023e161c9d28b4a85bb1ebc16e495b957a25a42618e7285bb2af462c8a290eaa591210fc0512e0a014410f853b00a20b7435589a085bb0b742ac88670ba64954286853b0ab20b74053892d0d870834b81438fa55a490c02893d504ca14f4991895b0ab208b416e86c3071e098c07f8033003e495416c815b04b20efc21180cb07be14acaa4961492b701449ea82651e810f0e1e1941a852f1564028822d05b24f5414c924304b20a5c4ad860f85324e0a14bc5590c1e0a5a545c299063d2a06ad18a5b80fe086a1dbc1f70ea2141c42d88432b161ea433893d3076e52c2374c6e90a1509be2bf826e942b3d748d082372299043608695c494030de43b3415f8412057a4dad7410a0d0a1e1f6828693673bac19145498a1615241e649b18052009477c479b80064e02377c57103121bba1d9c1fb0f3503de82f8f99005603dc7868da120ba0ecc4d840f7a0a600ac02c89b301ee417429e860b0b22155c82a83b5136103de1fe802b0a6e03dc40880ab20610ece1dc83b31e1a1f6c82a49b3876257944d8d05f20a63e64818853713620ff46f649b18a6e0e1c1fe8f988c8f191c39240fb8efa03ea435c11f09ba21aa4acc219110e1c8c16649238aae248a49ec6a10ba6219a467c617054a5a1a2afc93d12b22a22143c669045d01d617488cf00ea1b840de93a505d21d9430580732cd20b6c2af820f05720a1c49c93470c1a029c0c184a72af1157e17491db26964d1a03ac2e924da1d942af807502ae38dc247455f85d200cc10693a5008101d6136807504ca0ba403986d30abe08ac39886e905c65f0425592068abf0994369860d1161033693683af0abe03324d6c7592785269698a88312aa5267e437871493271c2438580a693030e6c06885eb0ce925fe26d8b0692f709cc3d249759cee2c12258c4dd1a5106e625881b8845f25ec4ba822f172a2a2c0fb958912f61d54a078261167925ee5bb9299151508be135897b170e2ddc1368a0104ca2cf4035822e92f725ec20a8b8e92f709b450080b716ee1d6486e497584d228024b4c499156d20de3aa8837038e22ca4acc11f024a2ae24aacf1508aa3de249ec11f02462d3243bc0a1150d04fe019853f05865e0c43b813e926301140238676925311d424645538aa609b4b57491fae761894acb491b8d82379c48cc68124e5244640d8500921f181405348edacd21b4a471d7d32fa12386b1c8980856b1d4403383112fd1063e13482b506460ad432c94b3056a189c32c86a506360b3c35a93db0eb621bc470837d2ade1b7419e953f014e063c4a18e13042a002c969959f235e250403f8d01260230ec6818e0d12d22bea470c6b30645231629d850b0b2122c60f0822a915714fc45548ad87d22502455c86f0c4e0ae4332489b85b6158411680150a59224605a8fa6874f103c1d3488b874a0e8420e487790de19920dbc00d036d21be62d886f007d21d632d94b890df1a9432986590cb61d6c43a893b04c2029c0b2831b0e12088c4374875a55a1ad435986a50ca6196432d81bd195e4e943848579128e24e4211826903fe039c18d841d28664b4c9a7860705cd21be0de92071b1a0b9a436c6570cba250a235c46b278113e622c955084fb13e413e908a90d71d54ac795fe90cf14ec286852a8d631ac475c485388e6029a423d4891d4a493a3c3c90907591dfe1e397428e8b0f740198dc28e0b) (ReplayFast.packedGroup 6 0x87603f8f1901ed07ae53996f114e6019c18581c9043905fe53992251a7101ee1b8817f00f633ba0bfc36b164200fcb5a8ba5197a0d045f58803100e1ffc4218899251e1fb46778341099e07ac50082990dd609c4440817f1a8e1d6c32d862b26a21b2c4bd417f86161a343a9817f0b2a34448a7417f8762039c7a1805f02fe34f40a596f72b165264a418eab103905fe20b9555261e34e203dc371099e2c8401f8ba504d229cc05a806702fe351c3a8807b14c905fe1bd81cf0ebe196c87c817d02fe25dca4387dc86e30dc41308cee86e35ad465e8b21061609243d78a73007e2e945908341117e351c03383711e8634f4287955497d72c840fa93aa940305d40bb9591197922fe87c84268e77173445f46bb8d762802327c377040918263ad867f12a2029c4a395dc8c072b0c17c8c1689d737ac9e28de68823182430143a590de015cb77439d884e0846437871510de1d6c302860b17d609ac13293190dae53fc327886f083a13ac3ad848d04221cec0da93032912067a108c39d08220e9423c9011008608444ab464f80fa20c420e84eb0c0a073c0e881b3091a2fe420494870c9e2fca5fcc4130136121a5f9d6e70fae2bf477e4beb90de26925cec07f1b9e03da5b5c30b04751f5e53287d719ad29961348a6504c2133c05a89c91a0209ac693857d00d617341d949c9847626dca7281f713922dac532806704d6098469384cf0eaa0ad49f8921f1a52320cb2d8d2296d709a44e4c9b729ca161c66b49b7847631144e4826904d609845328d27136e133c05a8067056a1a0c69496fb047d272611d8cd703ea0c2c9be88070f322724532806717d6105448a8d26939308ec66b830b26fa201c42f875903ea31145ce89c916d65b324e4cffd098608fca7889c8973b2e7411d49b79a4e08ec0fb8bf314ca1ebc4db85cd28c259fa5f9c23b056a34a45a7d6fb169d2fae53292251a352bf657e806d00d627a25c9c76317252f9e427916097b31e0c63d95551b5d2f3e29f82b92ad52f1e9c48a86977b0ddc085454b83b207442a5467b816e172c1d943df87be108a1b1c21f06c518ce33d8632961b002c009822112911f36ad780e08f7b2c3434d42d3806209a4130850f0fb64bec9308047008a2f1c5e7824d00062e241bb851b0f9a1e241698155021620ec14992d1177a583c20587250b421ef23e6c26900fa2f1c3e69014977b04f4a6d47cd8f9a440c193919e8f9b0ec45de91030b3e4b543e688150d3d2f3e5e38bbd179e2f461fe9014979f2f1c109826900fa0ec42878bbd0796538c5e782331f724b848608e0121492f3e80f9109235200ac7004bc784d239b25e2d77d102e1e3c0d18d89000e4da25dec13723d92ee66fb914a976312243624853a576214a143c1bd050d2e7666b89891a510af600182bd001654525cad7ed2d350b3611b82350599156e2ad90cc972725343634b919ece133a447c30d0af6223c1ba87231d6d2e3e4048e8c97130de41be48019cb620049e445dd91fa072434144fd839223f20f2c1e50dba13f42ee91c4970f1c242784b778cc61e225b4cb6901ce13dc11f91e31f0608d48654b6996ba2d8e001832296bb0014109432190c20c84109455f8abe476a588d2b716212d6e45196471146597467f4b4d84ae521a59ec4232b36109a588cf0307fa3e32587d483161b4cac45442a5872a0a9410d42a185421c9410d82a320990a86150911f055a1e22150c2a12a992c2e3af925e961307f40fd8a56960f0a8c7654b05a54a084a39ec1fb2159079e39e81e695f72c14a144aa7868a2a9a575c2fd28e916ae37285aa91cb0d44472489b8e52226a4a9c1592c591e8e0eb87a28f031c9c3c0455b8552254a049c5d301250e9e2ad83a6851b0064146473783be1cda160c2c100fe3aec35a848f2f12514418f815b0ebe497ca63818295bf116c97546f78dee4f0255dc75f26391cee0ec873a83cf079c308429187de0a423c0c7330f011dd629d87748e870ba48f444d78e86492a25ac4b509ad1e7e0ef879e8e6f073c39b4aa39546424c22790849547116c8eb4a23839e077c30349e589be4e424bfc74b2c0525d626e95ff238214023fed70f14450d5e3a5949c847708ec58887fd15d60d5c117947b21010d5e11d8b1112fe25d43fe8aeb04762c444f28aa31d1212641a68abb06ae184a551c23b12fe2c424bac7fd15d6001424c47fd84d208ec588897513ca2c341308aa3281a2c1a1abc23b16220d0c1a78adf045e061c141833684771ff431a8975161a0d5c587823b15d63e14b2847fd84760d5cb3d8aeb0e2a1ace261849886af08ec5a6954306ae00fc2d2c22f00fe2cf21abcb4d12ea2c345848afb0afa169443786b30d6a08bc03f83572119169611d8b4d2a862aec4ba8b0d16122bec2be875b15d61d5c6f5871512ee1b742618b0b15be0cfcaab88070ffe20143fe87ed110a45749ef8b93011e4e842d2882b0f9e496c1224b4d800637cc36e96cd098608ec575803f159f037c99f423b92ea2c3411d857b0afa2c3c5848afa84772d341748975161a2d6c5878b09062e09a40548acf13ca098455180b504752d6e5ad800316992d6e1308aa3169a0ba45ad888311322aec58386450d352d6e4ba8b0d16b31d3cb5d4b4dafbe08bc4ba8b0d160e5a645a689e496975f7c3af869696132d2c62d8b0915bd2d2e1178b4b0c02)))) (q (q (ReplayFast.packedGroup 6 0x163c0888b1f04d2157c22243b38b9a02d41d944458ace11143bf92ad2661157e3e4858f022205f458f826902a64b7c2b384450efe08c49569332888b275c4288a9285cb178c65f4297af1e558a12dc23b060a0be4609417d8b1e044413880e70b0604440be81530d421aac60886130cb65f3c2e9827118324ab4b64417d82fa044413880e702a61aac3bf853b0b2223142ab825b0db61f245668d95000a0a5a12dc6ab0b1e1dfc374865b03b105f6355853b02fa164446286dd164614ec0be8591022209c4073825b041a1dda12dc53b02fa1aac6d6815304b505f60a98f7d28264dec15c920882a7044435086ab0b1e11142c295f10c4e263c2af85ab04e2105c0a9941503ae265c0be41538bb244440a982e48b571a842c786ab12c21a84355858f222249bc0e694148abf1a842c784450222161415c95f0888b163c29d8d311c820ae42c7853b1a62164472086ab118a371c36e8b2282231a842c7853b0222157c2228d3104c60b9413081df181d157e49d82591f2111160888585088a157c29d8627131e24ec2d589648abf163c2c284450a761a843d586ab05c238dc12c92550a1a1b0a222c6a10d56163c29d893d0ba60964af7443f8b1e160a0eccc1104250446355858f0efe14ec956826304c219e408896b11a621644607855703b2077c657825b066e10fc566855f0cb60a5c6ca443f8b1e10fa12dc2b91ba504463bf8261255a163c2e187b103be096c10985850a76045c36f86ab0a1a1a843bf858f0abe0ae41068111088a0efc48f45c38a7616143bf82630cf2098495686ab2e0a09642e18015022e143449e86df089a1f249ab8955255a1dfc3e488b91cf2184a45cc167128208ea3e4c58f0efe084a3d8c58f0efe14ec12f852312765f3c3138743042519e603e850f297200c497d95bd2f9d19a611796c30cf219a23d5c653127605923d3c60b1d69163e0018de0882314ec8dc8c690822163a3a3c70b0cc50dfe1bf80f68d6302dc7d34679894a488400c83e48c135a64b3d45a384d659ea2c1c43f0aff0f1c10944eb8ef63cba21fc2130a761ac21b8c9bd23a2041413e4369a77e30ba1afc263084d0cbe2c1811685fb087c17141eb8b6e1f5a0bfc17f03d642ac07d96eb0eaa503c0a0417f83d60bf453b832f00fe373c0bf821a865f0bf453b80fb0eaa07ac501836b15de098426785cd065e29c4a2f885b10ae1f9c1af8a43059228dc17c95fc86bf1fb41a486d129561e9433c8273137228da197c0fb06d62bbc13084cf122e29742e68763063207ac50182fd14ee138c855895f0ace558a17ec2fd0dba37cc17e86dd03d61d8c03f8dcf1452098426794e5173a0c5c6f58a3724e61ad410c902885fb07ac5018a43169e01fc6e7843f145107ae1b58aef0ec603ecb7d82fd14521d541308b13099e539451b85cd122e29740f583a510de54646f5848914861b2ca258a7083d70bf407d836b15de098426785cd03ee07ac53b42fd86d62bbc07d8b1f05d20bf426188d9133e351217ec0670eaa09be34181c927f907ae4b387d682ff280c1a88a2881f722e40f5876301f601ec62c837114e60da45d281ed1642539410e8067062e22fc6478d4912ee052436d85792a1a251c3d5879702fd07ae07d88b900f631641b4837114e6351c1838b210c123c6403386db2562130c9f540fb80f631640f58d47060e22e407d875f06d22e946a0817906e229cc0f68b211e3201fc10e8067063e2a041a28cbd0dba5e1c13094291c7e23842678361016a1ec40a58d3d2f12522492780a7026e55fc1378d0e83d70da45d28d4102f222e403d8c5906e229cc0f68b211e32539410e8067062e323c0a4835f0f6202d40a0c261099d03ee1b48ba500f631646a4835115022c8203dcb2106e207ac6778a7300ce03ec03d8d4909d6351c1b48ba505fa18d457540fb80f635242758d4706d22e941b88a731376323c59081eb19de0c4c1648cbd069205dc36880fb1a7a49b4139832f0fe6217c47940fb82ee0d7418880670e8e07b4338814b27a605048b6957701f61e9c2bf856f0aee18dc05980b70fda52ac4be85a3158901ee2758371164207ac677807b191e05241b88d47062229cc0338369174a07b43eb93f92d3501ee189807a89d70dc45398369174a07b43e48cef063222fc6a4865b09d62c8403d8d0f191e1c5417c84c3122122fe3e48cef06e229cc1b48ba503da517c42e82610f2e133c40e8b208f6713844c2460986d21ecc331807f1e321c921b4cb210c120da23eec48d0425182659088bf1a8e1d8c3ee8d490c12343c1b88a7300d223544df48bf8fba35243048d0f06e229cc5908069062226fa3eec6091a1e0dc4539839d1a8e1d443ee8cef2fbe0ba455c8b208fbb351c1b5858705d22a14181807b18b1182659083690c1234e41b88a7303e6019c912879710ba4d7c6a396fb18b21e543d490ff16ae05243ee8317191d182630488b98f9233ba304c37114e607cc30496fb1a8e22e49af460998b20dc43eb8a7303e6098426780b500ce539407087950f2e1f9c42e897f26be35246a38b130c12323cafe8d3c917321743cb8261099e207605a8c6088ef05244ac4369a53233ba17ec2991642351c1b88a73137622e44798cbd10b60b243d48c8f2b1a0bf41b4827308ed1f763ac874b19de5f7c6a44753a8ba42ca1b8cb2104d233bc18582691af5) (q (ReplayFast.packedGroup 6 0x23c11d419b8b9a259cbc6829119d1023e2b3822f19c233546c891fd1cee094c6398217046a023c18a8ef127b20d520b0c001047d02fe0008269003a0584b7f80bf09c613746794161803a1d5400082692c36140c42e8885093202fc163853b19a62f4cae681610b9a21ac9ba94ed062a1a040cd81c90f750b1e3aa9399153e1ebc03693d882c31d54b0d850310ba221442d87a9093205845e985cd12ce40aa0b0d399153e38645e040bf950e2cec48b8b74803b0004136826912060c9c1678387003a0b1c24c806d17024f6407d401d84da007413489030002586c19383870a06216494282e910660fb467e8af5170212a405f816111fa03ea05fc26d16de02fcad3848c87db09b499f830b2f2d0e1e1368fe30b0e0c2ca348a92864f000411f8447070e105c000801d04d2586c13683ed106639041398283064d0fb6136849919ba0fb41e79160888f105c136801d04d2240c000961b05d20c5411f85030932215c63c8bdf242633921f6ccfd17be2e046c88ce4870f00741348001070e13dc11f800301ce09b450a82f728b10e1e00082692c3609b41e3858525be382c34095f1017e09cc193cb6f1206141c9df885719fa2e0465287ed1cd50b3e1368d1717162bfc667830b2b310076134826d070e105c2ca97410002039c76f82c7059e0c9c67d913709525b3c00e8ee6870f09b400082691dbe0b1c167832717be2e046728d91079e000c66e84f707d90c9eacc898917590b3e67e89891aa50b1e1368a931666566457a42919cee0f3c0c2c2351df905b62db823a803b3d3c31a81130039030e7a884eb1ded013e63e834318cd00062d58003000a000406180e701ca065c8a78f4302da013c326416d9fb203548a69695286a5c1a027c0c31fb2044c134814322a20ff416740018186039c072819701aa00140b680031fb20004b4a82130b061932000c11100021e3c40b91531e86008c8a88535009e0e1c8a38e4d1e3a452a027d15122a614d404482910fc610d437f915b2292013c8a540fd98321f5a061c0fd01ce08340ff88ef04c60b1c2498583091a135c0618957056e388c44581851b864014a77810c858f000c5ae40fd84d203f41de83bf2e4a000c161803f0d8a2da207ec0fd02db0f1cbb78b5c81fb039c106826903fe23bc131826d079a03f42478003056e00fc0b68dcb24da1d9c06186ef200903f634684890b22170c0ff80e704c600142f18417041a039447781970532035400186e105862f9cb4a934506a64a4c223864d0ae20b1c495808101fa25147f440fd8046028c3c287d907fa44548b4832701f9178e07380032c4d170e0ff810725b254fc276433186623062083c003020d16c63288f62820f1d6c32d883106520f1c24680e501d2220441880a70dba1b6c02b81072aaa5c947bb4107820e08343c682c48b2316442d5c003007e4ba22c8c005022608ec244826900060adc87c85910286388c642459184da1d34a54823a8b1703a407280ef2ff505b61e3848902b604d40b6814304d216e443084c302262094134826d2d3a161c723416d8286044c134823b1f0a5b0c0b687a91006216c2dc937d098622a466f4583826a039420e819f0b71154e2a9896a8abf38540ad938b008514ee5818a892b322ba2254c26d2d52333a23cc23b023a08ba21bc4a908950fae136823b17ca332c39d8d0485ef5a5480b823716210b3e136823b1f0a05b43d488031c960bdc66e419f8c9a1234134815b059e13b40cf803e859f193424684791252124c3a28ab481fb03f41f5403d8b3a151c29787c3007a48d43b48437238e5c6a071c2cf06ee0de4071446392d65c4c3484445832e30ca196c45f06590bf617e82e0875b197c3858709075910461099547160a1a4c5e8435587fa50da1a9cfbd07fa43a2172cfab07fa42d211cc1230c8d05f6a728c3c805f00bc4ea926082a7054c0be928b06a5054e1e3817d2516162c3b1811102a62c7c4b8870f088905f6134811106aa162c3538319062e1af40a987630ace098411c84110f0605f4231894105c9118e0a9823d8d7a044466442398f36003c1aa8153062e1af418c82610222162c9e282e90ace118c1498cc90b0608e43e287c7251e220c11e853b18362efc7ff8ac6847b2eec629855f1ced08e611c823d00ce2acc10c8a988b0728bc5158a1d1416289c29d82190fa239da2afcbbb0432305a29dc749243a496c2e58bb688c71d8c2318410888b09f40bf4411909605fa1aac26906320c5c35e815302220d543c1884b04d605fa1aac269273a0c6435e815302221a341b5826b02fe5e14a188cc90ffa3cf47c485350df6185c32588930ff60d541938f3285cb304c5da8c4b246e28920bec5d3081616c20a9c53d2ede4a6c305876324de073c58f928b00660444915817f02a6253c27b91d082a70f1c491848d292a542a088c1110822044429d860b0efe576c75a8775255a47dc0a941658b6e137c58e4153837a2cba088c60b02fa09a4213817d04d205fc0b28585088a1f24355817d0b1e49bc0e881cd03d2044458f826902a61a8431a85670abe0b94aaf886685cb159c2e9941505ca0be42c18b6513f2503459c4583ae3232344e18c6a8abf18d417c830516c2326c30189c32f9e505463641658b0a11143e486ab02fa163c93781e902a61a8429d85672df205942e2967f060a180a222cda102fa) (ReplayFast.packedGroup 6 0x58640009725079a4ab4123c3b5043504c600d811104c603a4072805304d20004073804302625c943d183cd235e17a429d851d255a2ee2098c0e901ca010c00d811100a609a400080e70a7e04c412380af2171091e19b833d0cc20b44967413181d2039400d811100a609a400080e7063647246088337015e5a8200dc00101ca051c00d827d00a65b2200dc0e900a609a4000826d01f61ebc0be85cd048e07f412981310035094e4079365124d04c6134800102fa04c4a8880be8263091c134800102fa04c405f424784da03ec3d785cd00a609a42b241318ace09b407d87af0b9a09a4000817d00a6039c0989557100e20d41238417079a27241c685b727d234ea123c567048e098c07480e500a609a400080e704da3444362831b286617b428a8521031216a48d79512848f091c07481bd22ee014c276424784d2212c000817d00a6249c05f41ff8a421564ab4418f815e086a083c41707cd03162f48f452a8502fe000807f00a609a410d823f0189014e00080bf2e5e02fc02986b50d4a1d6c07381070ba600440c787130db65d14324418f8e12264c2a48246820f014c437800100fe02fc0c782e904d2041c26181ff1cf2086c277973501bd07fe24c8da8820f014c43780010eb609a438986dd1832037c45d40c5a5e636a205fc00104d202fc8ed803f04d200041c780c50932130cb4a40c58002169205fc0530ca61964083893b0e721d6c01f8269000209b407280e902225e440628c110e6a251c05f848903b21764b40967d2e6613ba0eccc110e7257c42ae8742820f014c329875b007e09a400080e501d2044408380a70db61b745c38607018a3044936979b082e16fc60c9542818b161c06241078d021a8c0ec40c78306120a029c0c700e61804063800100a5031e0638107082e09a400087152bba1a5c3d0875b0646084a063c107082e031c134800103fe098c01f87152bba0c6c19189b30eb60e943c0810b24d21232083c2690002041c38a95dd09865d8c4d9803f033712641c7419187c60f9428c8f04820f10741348001020e0c8c0c8819a84a313743eb419b84761c546f584c30fae25448ab849919b2048cba9419184d2000408383232e521d6c07282632a8212644bb8ce3028e307a083d16104d200fcb0d826d0e2a18042618499020e33720c6c4910425051e01985fc820f051c66f40c5aaa621bc1c740bf8abe12343628ae725ae2ea2029c26923b500060018000803b1f5c11d811f045d000600e80bf0cb6014c24797710002359c00080bf003a196c029848f2ee20314384870b04c649ca062c01d017e196c029848f02b25a6443094d7082e0ef4083942503220a1a000c01d017e196c029848f29ae0ef407380c5003a02fc02994d7077a196c247826d1a16220434383650cba5a64bb88861041a0ae420b81070002039c0c68287003a5094b4c80bf0cb6014c247977110c2535c20b83bd020e0a640c881cf0f3e0dfcb4a89b683230074b4c80bf0cb6218400084872d2a19a20c6cec10e1613bc37a819108f611cc260818d24f5014e00e9699020e02fc32b865b0cba039c13682b900a6165410983211dbe45fcb24926d0afa46bc9e5932f1c3a0eb2029c0bf05720074b4c865b01ce105c0cd83cd2e4a014c190419b822202fa083c2c3017d03062c38cdc817f000c00e86eb0002039c06a9699017e03041d884170e2a041c2bf94e3033659f41289345104a094c12ec23505c9094e20b84ad04c603a407397250ae252941e6425181be437c7a196f31fb1066e07380d522c2066c8748fe72de63d420cdc0e72d5a170443c881502c31a7c94b8ef6820f007406087150986105c10780bf00025a64b0d88610c12041c1e383bf04ba38bc15b95de820f09b476f92af10ae20bc0738107109e09b476f83cf04c615ec58c9419271d041e1319563052e0c445fb40c1817e0074b4c80e704da165406082131dbe21848bf91af0afa385420491cd2079030624980bf803a041c4a7401d84c60072047d61d19fd0076000801d0eaa023c05f82692c3603049be8499100a221465d8989111e5afc5ac86f9156103063aa961b25e2140c42d885d1132221406087f117c217344b38cde818333fc5ac8be2817f023c000826901824bc4000801d011e09a4060961b0eaa140c42e888502c2463c188938f19fe02fc0cd85f482c32a7c5ac8af681830c3418596ed152a4cfa047c001011e0304185816115624f9c53f4161811e0304185801d05d20004134961b0b9a08eca3d89672ac64cfc63e857d21361a041e995a7051a588c489883f0dce11340eb841709ee262a060c08f000209a4b0d801d02c2173412880c112ce328411780bf047503062e682e92c361d5463e8af9170a32a4340891702ee20fc20b8ce925e203043dd850284a3058404782e904d20074000825118fa1a04b118283041a4f02128d61b25e2066e2e68967064a1d54281956310ae08cc947884922ca39dc12881c7112a54fc9e38cda82c3023c174800104d2586c00e8b3b17c62a7c17c8bc1017e2f2cad386e717b62f7427487ae817f517c42c887f250a138c1a488ff0da205dc266930b259a16cc2ff802d1b35023e00e8161093202fc20b800104d2586c0478be317ae58dc5ea408f803a058424c8755000209a4b0d850310ba221442b882f251e02fc20b80e701aa173492d92630336))) (q (ReplayFast.packedGroup 6 0x1f661f807d021e333c0d0c1ad0342345a0d6c2e90e2a130cb4641a181f60d349b7410f84d2109a03ecaff021e333c134807d14be03ec61f81230342041c5c58aff021e333c100839f035a0de457d81ef24be22b468241ef987e041c5c58d170cc60d1c589828f195906b657f810f199e09a403e8a5f00ce3d6a087cc3f020e2e2c087833f069a32b459f8d16821f07d4174836d100e217c3ac933a820f30fc083834b199e0d1465683511a2e5e1c0568c3f020e0d2c667826914be03ec0928197021e0acc57f95050343019c78a410f987e041c1a88d17068a4ce4656410781f630fc092819714b5036680088ab0e2903160f78c4d10020d3c1fb9406809700042104049867a0cdc15c8de6807b00f43c2403ba4ba0e0201bc4551eb20afc7ad402d818a4684025914f234e3fcc1fe8001000600dc0b191a90e5a00b201bd1a71fe60ff40158f5f006e586400b8f1d231602a43c7806b2a5100de7f98f5f234e3a4c01b803921e500de7f98037010e43ca01bc21b00663fcc025914f234e1a7c4068037217a00ec103800307fa00ac29b8435088a1da201bc04b229e000c06291a1006e4a7428b804d2482193403f403780923d7c7f990f3010e012c8a782bd223e000c06291a1234e3a4c10d80372352192400580390762586400b86b51c22041a01cc08707fa14dc01c8434806f086c07883fd0c6a117c01b82a506aa01a45b940498096453c00191a71fe60ff4a5c8049005a46a2062d1a71fe603148d48d5b21e50316062821b009634348a740c58986044c10d8ff3234e03648d040a98a6e205c415887b0d3e0ec4062404ba336043c000804b084e5fc40548f5e8097012c10d810f07923d7c0b3823a824f049c00b410fa34e0ff47f940db8002109a06ccd2f037a0ffa046c3b12ed2005a025c04b07624ab48d4827104ba3d7c7f98023234e044c87980870b3e0ff46ad869f0a26001421a899b101a036402e86f3245e023414081ac809709748d392831fe643cc2cf808704124ab48d482711ebe044c74983fd0096464c31686e1223e466c30b84252302005c34f851301b620348dd86f30dda1f0c2a792388097008c229835501b2017422988a1102249dc40683fd04e243cc0438de50ef64b0c2168e21288500b6087914f234e086c929881124ee205c3c7880d0fb248bc22f8539005a00c413680031fe604dc8c9804b0f960a3437986ed21e632c413d94c51c6a1dec93f911f065602d40ce85cd119e315448081a0851b5f94879410f821e086a143c0010e09043e13692531b76464c406911f246618c408780010a1e01f43ed90bd076215448c042718a6a469a136c4571fe6469c131c3fd0fad097609b919a84a7476c60892cf0c5506de0fd93112449069e1e48212828f051c0cfc26d260d051ebf883c904ca00d41094131aa7e51bc2794109a31e2f1a07cc0f927ad041e3a380e9a8521e2a073cac1073103967b483b9236903562478212818b0004a8b89952501030672088ca817f0004138405380a60e5470d4093826e3e02029cc6f0435006e305952c800b00ac58a400181d2039402980052a4e010c27b8001028e4e92002c053003609b400286bb04c603a407282690002024c08480bf083a0ebc23340bf803603a4029826d000a1aec0728093096a171406a86bd05d209a407384170816306411d80c11ff22304036857d17563e2a049c2690002001418d8053003609b435d826301d203940498417091a5224934840f0215024e00d826900020014a28841d012630644e4858b157d024e20e80d50036001435482690002014c13686bb05d203a42fb81071d8a06dc05780be800b035400d826301d20394134800102623044aa187350d02024c20b848902fa0314356819f2e7e094c2248005183243440d340058262014c002425381aa000413481311822098c00d80c50d5a014caa1809302fa105c02097b903ae1cdc0d38005800a13da0d3c98b15822afa0cfc0c50e4e006c049841704d2000409895431822098c029819f00825cd4bdc833b03ae1cdc276898a833f006c06a80930912112406286ad0e4e09a4098800102fa03940a39582818b006c04980d5078e105c000826902623044340826300a609b436085bd2e05024e06a800104d204c460880e901ca1cd413180c50126154c9a8862b04ba0cd4288409384d2000409895430126306420e80d518221a0407480e50e6a006c131805309ee067ca8885d6818b09a400081312a86024c60c841d01aa3044340801b0e561adc83c81a70919024e00082690262107406a801b01ce102404986b70189024e20e840b01aa0004134813118221a0400d80e901ca024c129425d803600041348131182203a40728253ad82010a098c053000204c42d2858b25d104c6b4a80e500a600040a396c881ab006c13180e900a609a400080e704da1d9cb978dff23b604c420b80d522c220949a29695095a5d8c308825c81ab04c41d8800104d2476c00d8dff2e5e039c13680d50182094c2bd97b084a73f947a795e71dc2021c8734131800209a48ed801b1bfe5cbc13180e704da502c41283eb1e9e01b411d401b8262006c02988548407399c8d6413182620004134805304a602bc0c9801b0222039c143851d235e080c20e84f31d8d0a1e02982690002105c0c8979f0405094e00d811101ce42e400d811101ce) (q (ReplayFast.packedGroup 6 0x28fa226c00113bd111e00089f4888b000450644278002282a212c0011435108e0008a10884300045094417800229ba202c00113cd0ffe0008a4c87db00044f943eb800229221f1c00114c50f6600089e287a7000450743c38002280a1dac00114ed0ebe0008a4e875b000453c43a5800229521ccc00114690e2e0008a6a870f000451543758002299a1b4c00114c10d1600089d88677000450c433580022892195c00113ed0ca600089ea864f00044ee4315800227c2172c00114790b460008a32859f00044fe42c78002281a159c00113ad0aae00089f8854b00044ff429f800228ea14bc00114f50a460008a38851b000453e42818002285a13fc00114d109ee00088d684f300044f0427780022942138c00114ad09b60008a0484c70004504425d8002108a125c0011481091e0008a4a8413000452c4199800229b20a0c00113d904fe0008a52824f1a045a440bd81e6045489890d90ef63f32052c235217d026e8fd8d42810300b411b800480ab3ad402a407b841e015611695b0806f521c7bb40059df23d841318005006e086c686895b2d2e3d8a01bc00508be00dc7b140059eb6001403d808100aa07b401685331df2029410d845f08aa3d8c7ac853f0786189405e809b1ec24634bbe8f570112091a052c03324363d6422992ad1ec5020603d80051e863d740408f63014a116c227821b027e3d62052cf43000a01ec0408f63255a3be40f6802d0a663d7475988170f1e0fec015932129a23cc2040cf5d03da00b42998ef90d261164483881310fa029479d966f04364c841558b5080f700140f6802d0a663be414c807b056e0ae410d8f6308be020427b8f5d26420fec1c580070fc502067a181ed005a3d8c34982990dd6381c0cc94e90b6101ee107820d000a015403d8f5924563be40408f5701120fc403d8f5903da00b4299821b0562116c7ae83c3017a5df41238f60810301ec7ac808104360ac422d86251eba0f0c04d408180f63d641618f6308b238247ae407b88a611547b182c30435015677c94090fad00167a1803f000a086c02a8081058601ea040c005043659bc79d8055006600fc7a18c65027a3d6407f80811ec614fc3318afb1fda2c7c63b408183da00b4349829f157a0be413f407b83da00b47b18693043600cc03d8c6524623d6479d829f18ba2af413f874b0292395a03dcef9005607b4016853305320adc79d8617299a4a3444683b1041220e42468e171eb10156002821b006600fc0cb81ed005a14cc77c80551ec6114c22c8f591eba319410481b103665f8c2a69291010210d41f884ed094a3d5a02ac25d000b00fc0cb8f4303da00b42998ef9022606f49d284c3000a115422f8f591ec6189408682090a7e2f3c32f81b5113e0f0c71b81e9013631f47ab870707ee5fe2002c113037a00fc0cb8f4303da00b429980051ec62f3c79d80f1053a049c9b4400582263d0c0f6802d0d260aac00288a3163e0da2002cf4303da00b43498635037a130c00082b1000a29d4b24928300aa268c0a040059e863be40f6802d163e4d5c141807500f63cc40028f60813741dc04d40bd8762005c05e8471002a1e1a123c59d101a204491a927707b23ac424a956c84130ec495e801683db000430582791eb50016297859f041215f42b682690be617c42be852f0b3e35dc00286170c3618747b18869114a4ab410d89b101e207b41fe899b18be1c0a0f6c6171ec64ab410d829d04ee3d0c01b92c2800b3cec2be852f0ace021c2cf8247057a3c842f2802b0d3e266c21a8005101a1b340f6922f1c6a531412587cd0f49091e2be852f010e167c7a1823307fa00ac123869f133610d43e9880d0fde48bc73594c484d34e1c34f425da55a086a02acf611e623be42cf802d0a660ff4015927f221e21cc1d8808d002e48d47ab952b00a9091e1fe852f0afa17c434f8005110e3942108cb11114d004636c8659002225446f185e70839081e3b09535259e099448c4199807e06620f7c68b105107963ae84150f69068603381f4820f09ac08382e90342000452481e515d233ac01f806704ca334c4698bd2820f06841358ae90342081c13580011492041c03381f519a2084466981ef01c21e5c42e847d199907be0008a49016a07ba103c26b03c907d682d935e83df09945e941e5800206845ba8a4915d2019c0f2969b199507960d08ae916ea000452487950f2e1ea442e945f26be334c668860b1dda1c6461441ad83ca24720d0c58703420dac00082e922fe0844305868106523a8448e93be83430dac0d0917f0b0d0686000875903420dac340858705d217a43059535277e12341a195a706162b720d0ca6303f20dac581883f00ce1e4c1ba81c927d9041e0f98ae8815b01fc123407d8342041c03e82132a3e02b40d6821d03de345c0a9832883df01f40d08aff015a06b410e8b8b01f61d2ca769375069205248b541ad820e1d8c03e8d42815b02b40d0caff03422bfc083807d0ec606b468b8305187e196c0a98404835b2bfc07d81ad1716047c26e81f708fa2164942930b195a07bc61f82c905f232020f7c30515fd06b6083807d163e2bfc0d0c30b199d041e68a8aff06220e8c03ec00300f902b62c38cce80fb01f40568107199e068461f410780fa041c5c58c3f05d203ec1348aff021e345c0d68b1319020524ac341ad892601f2087c39d0925) (ReplayFast.packedGroup 6 0x1b74aee875b12ee164418d837d00c210540f28697015a1264280885b0f52045c3eb83910175045e8c685a1055a39e456081b10366187c01982650b0502ee7c08efd022608ec9928cd8815b045ca974061804a012c6f593c51bce20c46ab831b0b222544b6882e90e2a130c36e86cb2bba1d6c4bb80bf00c202b41de825d0002034420981292e220f3c05d8053022f12640a840bb81f61d5424c8ced2f52328a056c025017e012c6f593c51bce20c46ab831b0dae0ef41334061804a1802025c025073a1802012c1110cb2196c10a875b004a194c007803300961ad443a80bb0e261b6c225837f154608dc108404b804a21bc8fb8b2e80230184329865912720cbc1358875004a21bc3ad8713284a1b7436d89c5002225440f28ebd1832037c85d401190de00943ad87130db62714a12826b0cb6012c012875b0e261b7403086530cb224e4197826b10ea21bcb0c91af01be004419840618ca6196449c838110ea1ad4197865b10de09ac0b386d31bc61b6c3518025138a0394025c1ad1fe24062012c6530cb2196c384802512720cbc2bc83812972081c369402580c21c2426180bb0ca6196432d886f009600943bf83810d6a059c1e4802d127601fc1bd821b1ae207a429d96c71ece17cca0f4025809602b401283cb02c65e42012c04b0e121d6c0128549238900963298659015a24ec39c804b0762018432d886f0eb61bac2cc85d3022e163c00280bf00fe5d2c10d96bd004a4224497899a822f0444bc840ad84ba1c2432c875b014e2534030865b10de13bc45d83db2319012e384804b128e045c03083810cb621bc056939d2c3109de13b813e84a7019c2ee42258eaa507a030c0610ca6196449c894304b9018638485790702018410941f988ce2b0c11d8261133a2a62030c65b10de07e403f875b0e12029c33e8117070218ac3298061054e0a6cbce904880c3196c437807f04d6130c05d82610452089429d8f672d8e094c03089a284a714ec7b3946d2d8d08968468233205107e632d87090eb6045c1c0857904a6084a05dc65b10de1d6c08e80bb044a07e419f82fd06da5cda19fc33f098602ec3ad81f90cb604742bc862b10de31dc979838e867f02ec30b42fd86da0cfa0fcc0bb0eb6434c08e86530cb224ec49c80fb099e21bc17e81f92c3616f43aa940f11d10c0603f853b043507e617e811d0ca6196449c80fb128621bc1e18b7b173615740fc875706e64f8c4038835276a0fdc3eb42fd8ca6196449c80fb1286089408e886f05fa0f0c5bd8b9b0fae0f141808a8e85fb04743298659127624e407d84cf044a0d2c17083ae844b02ec08e86530cb2196c437875b16a230bc112834118460db438984c305f90db6315910c85fb125449d8939099e03ec170d11711d1089608e865b185e125405d875b21a63a2205dc11d0cb602ec617886f16a21b7461183410db6315c24a84cb1d1102ee36e811d0cb621bc05d833f2e6d02ee08e886f01761fcc36d8225075e495c5bd87b70fad089608e886f01761fb43ff961b05fe0db205dc0bb023b09ac0bf40bb8dba196c43780bb00fe180a05dc65b10de196449686db0dba1b2c398875b067e02ec17492e4817701fc10d811d017617641128b4715a10476570811d16d90896139829d24da0b843ee82fd044a059c3b5433f867e0d2c5b645d9954e515c5d144d58ea22c3a0e8c1d10bb1031626a80c48c8f14f48e645fd8bfa2d9a320c7391135082e1058ac88c6307c44ba46298fd657ca020c2e900810e461c8824689f7105427d4627acde32d2034c069137d188e34495ee8c3b1834487461b8b6e2bd213bc42b04ed13e627c8ed28bb722cc0e3898483b319fc38d416782ce13dc35186b5078e264c4a385db04b9059e35686b5077a0f1c29f816703b2199c0d7850c83b3194c1338c110b0e0e3a0b3c53f00fe1a8c35686b507920f1c24481670ca6076405f841512721ed4b1289c483b307642c8853b1b522e44280875910ba4efc2c388910f2e0a9c0d1906f1015076607b8f17046e424a0b3c07f0cce55ac0b3850d03b203da0b3c53b1b522e44486885d277e161c3cb82a71016059c0f146178eb61c4a23ac6230dca14aa078cb0300ce0f8a048c4a52a0e552429284751c6202443269228817b4da409580f101791846183857b119a1c8c320460984b202fa076d68101d9164e39785928c0736a4b9b821a8bfb21bca14400180025b12087c001021d039e00080e687bf00041ef45f580025dfa2a5c0010a9505fe000817e8be30004327439d80020e722f6c0011611179e00097988bc7000459e45d9800218a22ebc0012b55170e0008afc8873000421c445d800211720d7c001035d17060008c0e8b7f000440f405b8002016a030c00100c101c600080708b7b00045e645b1800240b20a8c00102a116ae00094028b5300043b841d38002074a2d2c0012acd165600096128b230004675458b800235d22c1c0010ded159600088e28abf0004bd7455d80021eb22acc0012155154e00093128aa30004a17454f8002291a29dc0011b9d14ce00089fa8a3b0004b1944f3800258d2275c00129c10bbe00082ee81a7000406944d78002230a102c0010409130600089e8895b00044f744a98002232224ac001145112460008a1e89070004517447b80022882233c00113b511660008a4488af0004518444f8002))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c1d58ac1274a02bc002802d002e029411a90a10a263eb206fc1ad049901d603a83e523f201d413293b10da501d606f86d32cd2182c135953f0bc209940d880f900ea06d420e860d03de168c2a88109014205748a281e483df1b4c48d802709ee4ab4108858b010106d636991af079a081c8bf407580ea0f3420e41b18452125c11340f981f209ac0cfc587002103e606f860b04ca54fc3699073104a5a541a996690c1a5d8c252861d11621904005801307ce166428c82150532579c0cf83fd1fb63f7c07c8fc6833f45648b4911501f3151c34740df80b202ac135953f04ca182c0d8860d273a0f241e081470062016406f80f91bb614fc0cf94af2d8606d40f780ec833f067c11fce1d24c106d6b6184eb11f226b476640f9a73a0ec40a389771c8632ec27b85ef20d23fc487883852345037e0a380df01f225dc2088d9881f3051c06f803100b2376ca5b853f036a1b6c96280f903de2414af98e1d24f507be261961b09d623e4ae0969a836b051cafb41b1a73a0f240a380bb09ee08fc8cc91f701bd06b628c91f907cd069e9399671044d06962708b94833b02cc070418d8a5a0c4c288417f8b26097a0b3c645072a1e220aec551135a3e9c358889102ba2f5a0b0cac700ce120a0aec0b7016a51244c48aa4821f043c20e925d09f5054615d8e230c5d0336066920a821b0014016914d234a086c4d791908187054c05f40ab805602a60d3939c80573d4477b8537268a3cbc0868f53087e02a4061845508b6084c7a48f4d005605841d8843b08e2063448483a7070100ae01585370155030e0548ef71e5e167c0868f53087e3d3c0438537268a228473092c301860d5440688110be6068c0ce81a5245e49dc71a842d016a1b4492440ab902202ac00240a99dee04347a9843f0a6e4d140a8880d02c210ec0ae82130f9e3c740548f4682a303dc0868f531dee3cbc043922f02a1057607b810d1ea63cbc77b808702a34c7c1928d8d1e72533c002410d9e5e4d140a8810d01ed054677b832d00090436b378f39160e0012075c15f02ba0c4c936828502b6572c0b383bd078e5224135825d01d6054408684f7202d0436100810d041a033c259416784d6178a0aec15f02b60c4cae5926d2e9e1a2c0ae87652df608046a1825d0bc6060c395839b2c7204340658167036905760af868b02b624cc0ae831304d609740a884f7162208dcb4a415f84d6036a0aec26b01d708ec0ad868b01d6057412e80db00ce5cc4b25893302bd059e086854d2521057e3eb815b0626572c93682c92ee20adc002815f040204340da415f8dd608bc4cc8cb882bb03ac189926d04e60b24125823b03ee0574b7d87d72bb208ba0aec1f7071616fc188841f0fad03ae18980eb04fe0664bef823b045e15640138251071616fc188882681d7056c0758d3501b60574690849d04750576b988d37056a08ea075c3132fbe08bc07580db02a31d7c18997df07361a5c43681ee81d708ec033802701d634ccb3c8d1c81d7019c01382b51a3e094428440bb804a1b12029c7950f221f9c9478958802308ec12381fb072200440298cdf2cf607d2008c3910476091c0fd80bb19aa48943cb885d26be337c12381fb2b1223442808cdd19c2130c008870d0db63b5205dc2470476105466e839103f6562425c885b10ba072405980b10f521e5c0b580dd005225cc3eb811911fa5562029c391048e07ec0138ce106ae21743cb80e1016a2f5413280da80972adc05d8053186a11ec9ca88a3009611ec0298c3501762adc05b92a10f3222242e587490bf616dc61540bb985a02ec615804b0abe137c0298c350b6e080c31a847b163a14c42b3898d10ba1e5c42d88430f52259c2e485c70e462adc3aa80eb127e019c90c92a10132027c0e480b3025230c42448bb12b360c6a094c16b2ac211b2075cc2918560e0c61740d38af602b205dc8a3156e0ad423d40adaab6562439184b680a702b4616841500a502b6615847b156e07cc0568c3912fe21743cb80b718c102b60138ab708f6019c55b88a326be21743cb847b03e64892029c0531851024e2db84d30801018601388a280a7014c23d8ab7293a21743cb83f908f602d41328bb280a71d443a588a3009730e4013c025004e012c4d290f91c0e054c1af80be8097000c013c061009600946f593c51bce0ddc4e8895110621b6438a875b12ee0574013806104d6012c0bf80251bd64f144a888311aae1b74aee87150eb625dc0298093015a165c77e823b188e312461081f708a1024e012804b10624f146ab8deb12a25b44030826b02fe014c03f809280a700943008027004a012c9e2806113a21d041358deb12a25b444188d571bce577438a86eb00a602b665781d280a70ddc4e894f503621504a7a8377073e065ca71817f13a20dac3468261044e034c94e840300a6168411d80670669014e02c80ad00a64a1c1ac87fb11265a146fa864a80a7488c0298fd6815b383c2298235218d014e0118c26804f00940258deb278a01844e8871512a25b443a0826b02fe014c03f8de715825dac0cb85970226538c17484c307621bac12e84032a3600cc09e80eb015a009c2d0823b190a5a72013c63d0176114c013812907e25fe2094cfb11f82057c80540bb88a6461c151912a815b3bfc8db92231aa1018602580251bd62544b6893c51bce0ba441887150986) (ReplayFast.packedGroup 6 0xfc64880ed01ca1a0c4d181c9155e23f45a140e5848e0be419f403580b60984287803509ee0392076c31505f20a7a072c3c9006201140b1853f255a52dc02d81110a1e1f6c8fc8047219608cc8f14047898606f407689c7098632ec32a8b93259e076402380e480b701141e4803102c6152ca5b853f0a1e02fc08883e70a4618a44d0404787b6067a022c3c9006201142a582eb0a1e011c08e8f5507cd011e01891f90fb60f24022850f055e011c1628d630902083c2a582eb00b2016c64880d480b703ec828945b1292147c2d385230e5220c41f384cf1a8649bc27b81cd201e12f41e189c71345011e59691f90fb6143c15783c9006201142a582eb2772146c023829302aa252439c83e70faa5c2406a404781f6156c0c88abd092a30541f88fff1f6a133a022c2eb055e00c41e4824d0006146428d850f06fa1f6c8fc92611712016c3ea82d306ee04740238045063e0f14b698739085a104c0de442d823a1f541e4842d082735742098cc907e110b6bb3920e878b181c41d810b2a7e5e1c27a88b51f3d0c86156843885d70abc01883c904fa212c175824d0a362cb4a56805a85d70abc1e4884b0c5a00c4175850f23f2578c0c842eba862016405582a91096360415893ad2a96523c451842d05d50abeb3780310792143c3ed8b2d050e00bc1579261240e4804001820f1c3a0c8458f8d4311b20804394848501aa14548e88c9086430ee41e29791064110e68278e791f2e2d7c817442d8d260b4a1f1c249017d03c60788439160610b403e83e303f6562425c885b03921ea40b58d13023e048c5c696fb188510e641f858719a510b61f18d19056a2c0a0ccc23b00ce06620fcc1db024603ea009c01303f1107e009860880ab004c02a407d802601f203dc01300f50006009800087bf004c1ef441d80261aea07dc01301f50876009821c882f004c2f342d380260b4a20ac0130bc51046009850a87f3004c4da43f780261342116c01304590fc6009843887df004c22e43e7802617021f2c0130b610f16009913483a7004c0e943b9802616921d6c013226d0eae0099740874f004cae843a5802615121cfc0132c190c76009831c873b004c2c6439180263b8a1c7c01312050e2e00996a6870f004c5a94385802632521c1c0130ecd0e0600984ac86ff004c22c437380262b8a1b6c01319890d960098bba86bf004c5564359802633921abc013162d0d560098bf486a7004c20b433f80262cc2198c01318050cbe00983ac865b004c1d2432580260e1a163c013058d0c260098b8085fb004c56142f3802631e2173c01319f50b7e0098b268577004c56a42a780262a4a14dc01319e90a5e0098c08852b004c14b429180260a42146c01305190a06009828084ff004c13f427b8026321a135c01318d9099e0098c6284cb004c6a6425d80262d02128c0131655092e00988fa848f004c64c4229802609ea108c01315e9081e0098bae83df004c5d641e580262fb20edc013166507560098cfc8373004c6a741b78026326a06dc013181502fe00980be804b14fc38581b70a1a1c2401280db0ad600fc0ea85af091d036e009825d03723ed406d8111036e1c2c01280e900060ae416180bf03ba350c29491f903aa38c4109806f2a8e32441198fdd093506e60dc81db03c3000c01f41db83721c2c38481e106ca0756009903f04b906e6385802501d206de009840b04b903b63af80ec836b004c3eb80fb1a76076c1e283b48363004cb5886fc8187004c06141ad8026036a0d3c0130c362be20cfc01304b9064649582de828f14fc964865f004e14fc0a382b9267105760098ede828f4b24332411780061b12087c40912d1041e106820f075214aa07cc44308e6150a072c4bf138d037e1fe83f121890236791899280f3143407480272e05004e046800304d60234191826b002603940468c1901be1aa430e86050ec203e440c80030912242403c84150d6a0ba418d81170b0e012a03ccf1f00f103e607c860b011a039413580030636041c00983b9239903e6009939d1dfa039206fc0df01cb09ac046801105d2161a046c26b011902ee15c89b8811b02340088587011a2dac008408d80264584009808d0c164732046c237011a004c77e408d828e09ac9ce841507920f2c02c80e50022023405d8441021e08ba046c14701ca08bc1358011273a105402c808d01f2043e24c95990aca06dc69040f984d603949ce83c90881023613580e50022051c07c80a9061a023207cc01109320044b6183092d6a2b3a072d39d0792037e0098940811b12c411740179f5e0fbc7db40138c16004c06f8415273a1b4c07c860d002e46bc0468265021e03940d384f7293e009c24540e59df603947a28ad2821f004c20a85df273a03e48d7810f09f6547c24692070372121a00bc26b0026183420a810701be4e74369815d002e5a5413281a6802f004c20a801682bb004463f82f31ff103e6204801281bf000c009860b08120ba420a939d04d6037c0838f45033d037e135831a814b01ac036827880eb206c9824017820e2b32009c0750006005c132801907ce003400993608033147c28c8dee802f09ac03a80030322005c00683e70dc6582c191831b0ec207542dd85f722bd005e03a800301be06442f786492702085428b85190a360f9c009801904d654fc84e832306360a543b0868122be)) (q (ReplayFast.packedGroup 6 0x2b2a04dc645024a078c04d85911152216c42b8863107a2264417880908c201dc21481c103fa0fb4ae7827883fb1a340fe95cf15960844345815b2912493c1c68493080e592c57641fd83b608cc56c41c18136049434681c103fa076c0e58af883fb1a34092809b091e191414c866303c6164445488631012573c126821083830a641f6827909e656ca04dc2990c8a1a34092866303fa0e041f6809b091e093204dc12503fa0fb40f182990c8a1a34331872500fe1d4411f832705de09d4339812f287e113444b81c10fca0b2c139831f013508fe14c807f04022b040ad84ff272e216c226883d06de1184214924f29120984249839b0be907f632281e303f622a442d889900ee090c15d8125107a118421482990d1a198c3928ac100fe07f411f826104cd08fe12181fb03c6191411f82de84cf493c345815b2912124c326964b0be9051646e81448487078c12181fb1152216c42e888511321842126c16d23d9090e32281e303f622a442d883d08c210a444c807710ae20bc346812515b208cc594823f860e1352119d24f0d16056ca4484932c962c6a0fed1e702c6123a0f1c645024a136c1f6946703b5072e1818914824b049426c823a83572c2c0a0946704a104963a8864505321a3427f885b10ba20f444c888508c201dc21481250e4a01fc039869929061c8c0d58163119a0b7a0d5c723119a0aea092c68d0c8a025c3a884ff10b620f42308429113201dc0924163a49e090ca444125853208ec0cf812500fe2a0c73c802508125acc845412584760a640398e3b024a39e401281bc824b08eca148ac107d225041609160812f049426e95710d1a0a64322819700fe1c9433181f1248e2164942885b256a20f42308429012e15ec0cb8373042254ec01293e509dd05161308a9a812f191426e81f1060e1ef203bc2f1025d012e31f80fa8027004c025849480c319cc4b6404b8096004c26781fb11b6058a025c26100c2012c0138c4e80c3228c00996dc8097058c9bf88631012098402588bd2546058c9bf88631012098402588bd1d1201840098097039601da08ad2cf022225c204bc013101d01861308013009654bc01392a2805316dc2d685b326fe216443f928510ae21244179673145a1b3cb3093c90052045404b92cd028a1854446923510721f0c3b483d7087a0e4c20340138026018402581ab23b61262009c01300c2012c0d5802703c6120c24c933f0686072c24841e38356058c030804b03fa4abc4318809117a3a24009802703960c2c47841cb85d251bc60887270e6601e43138de7274a3df4bb0853d0739004e0d5816300c2012c0fe92af10c62024009832b1d1222f49518027124a078a030c0610026072c1308b3682330464aac41cb84c206ac0308163084e2a649bf885d0f2e058c3aa82b500ce4a8445181c9163e0ba49fe41ab8986136426281ab0396313a0d5c4d9002608bc025890d10c620240fe8c4f0096009c45180731cdd018603084c309b213141f181ab03974ac436d8c488357313c030c16300c2228c9dd885d02c322145ac406182c6173401380610906119c0fb896706690186be481628027004c451802709ba01840b185cd03e24abc42e888510b24a1442d883d10be065c3aa816109ae120c03f84670a76269c2fd8917043615d42b685ad0de21bec0e584610c3209a431881ab046e35fa0b0c4dd00c20b840b1406182c213740cb816300fe018427b8261176a2e445df85b72129058600988a3004e012c0f8816309ba4abc4318809032e08cc7448e5b03c605842ee42338096396c2414061802601820cec05d0339004e009804b1d7e004c34691da802708cc0f8816309ba4abc42d8899032e1d7c34b80130c6a273a119c23f1d7e08cc025423fa39608ce0cb84dd09ee07c40b192af10ba2214130823316b22efa119c68d0cc6058c31f8d851bfe15ec8f841e18ce60bec2bd8f7283274fec23e41638326228c0b1832483b302843d941938326012c19281d9016a09841b241d9804e099c3a582fd064a07ec630879710ba4cea0e9c14900a5064e94c82fc82c70bf40fd9709034104e6215846881f30fd44068389086210bc96540ef84c206fa054c0ef006604e2047c1532eb900c6018939c808f103cacf4045864a191414a403585ce17b43aa803519fe01145c1945f09c6215c42c87ed250a21fca9f8ca71b32141436887a52616228c23f8702808b0b9c008803519fe17b44c6885d110a26a45f0885910fe137c047838319e2011467380d10bd6011c1ee953f194e1b4427291ad16b618d422f84530152123c07c91d90d72421a054d48d094a5a22023c5eb01a200440e98940808b0b9c008803519fe17b44c6885d110a023c4e94035802200d40228b83008e064c96d404785ce1d541388ca7267a231a022c011008a136467840459c7610a401a801105ce17b4957885b107a600c91d8cf10c6a590201ac03503c22e0a01ac01119e254fc65384d904e2028417385ed255e2164942817703562bda018c031008a058c0544031808a058c02380350062143c11f405b85760c9c1d98a9a806b011402d8035264e058c13081d92fbe0b0cbd941d98ab21d44283819186220bec15d8327281e2a6a02dd4b90089011e6ed8044806b01146ed80450a7e058c01883c900b24ab4a5b805b0222098428785290fb647e402380352186) (q (ReplayFast.packedGroup 6 0x61e1d8838f16ae07ec1848b79170a242cb7584b910ba02cc00892f1110a061c2db89671986080c2ba856d0b8e027c0d0840902db05b40d2cf6b079246c20b6c87112fa48cc31d93b6823702d425c4117871e082405f8035035a54fc22786d1065a0044ae185b709be216476e92ef2cda21fc2e583470ace1c041ff80130c6a0ebc08b811987925eec7c684a5236d02de05b801101a708241968197186e54fc2a740b7871e06040084075804e00d60b6875501a607dcac4885b10ba226444280350af60c44b71403582da034c0fb958910ba1e5c42d87a900ea00d44c1827119e2067467b80672542131405b80dd039202c42ee811902d5034e0b687550b222bdc03088eb15de5bac069857b10ba556cb728797110a171c2e486390c7e190c0ce96bf0f821dcc57c84d900e62a1c0ec97ad014202c403185db0236002205bc03519ee1d541388d55098e5eb442b940f0d062e0c4248be1038e02dc67381a1079e4f1c8ae8cff18b6329a0d0c71707823bf20c3c5f90b6e0824bd68b84830307ec0d2416d85ce0cb40fd83910342084203ac16d065a01f4173839100ea08420b6d39d075a5d740b6827119a201ac145416d8ea216449ce83ad2eba141cb3f885b0e4622647b9917f014a0a2a090c06715d104660908118812f0c245c28b7916fe025c9d440d38b22034a0b3c3af059e57b416840d381a62bda0b0c379177905160e8810082832e9c54783c301f65f645d0412580623caa076c57b00f9031e2ad80c6817702ec4e840d981da0c4403040c78562004a062c2012fbe44ba053d1c30679025e4b7888880c301841f68097056607c40b08381255e217444280a704f2009c18a8b59018d029e03083ed06d6009c06c406180c208ec0538141012e0acc062827881b309e40b08551093101860538141098203641f686cf07021d2404b82b302f2156427487b90652004c092844d04c20b241a2832706c217340a28061062905161c083450b9a058404b82b302a61d8c1f2895f07b215f4ab2412581b20fb404b82b3070215640a240d9814e050404b82b30702009c0f8831500ee491c009885b10ba226444281e1064e0c4c1648125089a4e8c1ec8841080a03641944161814e050404b84cb0565029e1c080a707da025c1598559028a54fc2264145a8be216443f928510ae1fb427186d106921414735930b259a11fc00940a7814e0d1404b82b3070207c411d84e1255e2174442802716b20c52053c23b2a7e11340538097056607c42708381255e2e3c43140a784c209e204bc0a7004e0fb404b80a7004e0fb41c0875504c22c4c1a2823b064e17342db81c316a9029e0538013062a01dc2604125870209849cc834481b30e6c7bb40a7870208ec3aa80a707da009c039831509821364b6f827909fe098442e81610689029e1c0823b0eaa16dc26f80972df60c5405384c0818f09841a24097812e1302053c63f115e13fc390885910fe5f3204bc09726de09e204dc1870091025e1c0816d04f20d0c2268187069a004c11d84db0b2209e41c080972dbe217410182e9110a18fc2fc83150ace012204bc3810b22263203bc6450d1a026c03b8097014e10a422480c701b2049416f96eb10b622640b341258c8a01dc04b80a708521a3404d8449018e23d206cc8f50651031e14c829d00e62dda053c0970ea2029c06381fb028a5bac2818e3b098a0942063c0770c8a0ca40638ea704f1031e03b83290702029c04b868d091e1d443228299060e520c44e884512ba06ac331824d07d9029e04b868d00ee026c322829910b6226406c80c706521b2417480a709e5036603b864505be0c1c36440c7812e1a3403b848f0136044c14c81cb018e2bc433880d90cc6212a063c09700ee026c322868d034e029e247811305325f7c3318f64812f01dc04b86450ab22a44183965880ef025c322868d014e031c15982a72dd6216c42b8899105e01dc541868b02b65224927838d0926101cb258a8c818f1a3404d8113024a029c06c866b274a031a06cc0732a6e08ea053c125014e060406c913b2001060609280a700e610a404d8645053206040e09467035e16aa0e0c073042206beb6f823a83032c2c0c081fb035e09441b984c52b924e6c45441818ea211340a08181098a1b54a3e84a0835f01cc3a8864503f65b94b7583670ae615a442d885710ba226442488850d3206ac38f87230cda1314250849f0bf657240e3859d11ce09a44c240a7824a026c04b864505320acc15396eb0396216c6d4889900ee2a0c34580a718f649b40d3c2e902cf15ec34d40a78ebe1b7405388dd035e2e42092c09b012e0a640f1814510c620240928a97054e573c6d4826111ba29fa092c19f0d1a191404d82990382078c0a2885b113201dc09281fd02ce31ec0ad8863101207ec089839b047e062411d84d903f2573c4c88211034e080a0fcc1f903962be4100804311ba034455841678c8a078c0a2885b11321a3414c86630136044c3c48167053a08ca11fc64503c6051442d889900ee04940e0868d0532198c04d81132c723ddc0b382e90467261c34d857b03f107f6249841483c7025c1f682b303c6218c40495cf04f2080404b82b30136044c9cb93650899078e1f684db0edd070634687510c8a058c09282f1025e227442f814507da136c27f414583f65bacace81da824b0c9c15d81cb028a) (ReplayFast.packedGroup 6 0xf2c08883b10146031c10683c7022a0efc05b80c7249a054c00382990fae031c926802701923a7c04e8b2528de0fcc4d540c9818e0ff46fd83fd07f6493403080a10192425410d813108650326095853923d902deb9d95b52b52056449b40a3878e044406383bf02aa49340a9817d0425027659293e7151d02562aa8a2303fd024607d97470769000e01e800305d2024404a82c316950256048800305d2027449884f72a4e06cc58f848f014601bc59a82610ae20254052c0e506220bec15d40958b6e3caa048c003013a130c0898007016e13b4a9f80a500060ba4089803d0986027405b84f70366549c05f894b008604d4276892b012a4ab4b37820f01220f842558685044614aa05bc02700e640f42a8810902ba028441b40a3807a49b40ad815102062d2c27b81350c9a033c0cf4003807a000c26180a3004e13dc58f80b6814700f415b84c3014602de24c800681470274498803d255a2d2c27b84ed2a4e06cc06a80a322c2067c20683dd0d71028e06a926d014602da060c1b719260b94a368bc8816f00ac85780b7046a45ec8bc9113160e439a05bd0b5214e427c58390b6814b319cbda8c7c811310d4043808921c1028e1308570813b0f1c0d6409785ba5d8412f4041804e13da01ec03d0081024e5808b1f0bd101fe01586ff2d2a0662020c0312536146428b803329ea01fcb37813d01fe010405f822b0402401407384c30c42024c1748b1f01822b5a049c0332536145ca7a822b2cde4ab463280130226024c11d969d03ee56dc0a5850110b61ea40b7806707320dd40938162812700c48c686471dfa168415182351f510106019813d01fe59bc1308041010b161c00340758ec602fa035c351010100f61de81ac80770b0c009403580d601b40304029876206b200fc01f005205742a8917f0afa4e74bae97548053124c00fc035000e0bfc00980292c92218400f82e90076481cae592ad06e100ee01a800705fe004c0148861003e0ba414380bf026a04cc064864d02ae24ac04a966f041e088c29388b6806b001c17f8013003e123a014c00705fe004c00f848f000e0bfc009886105d24e94ae5964900e6007c107865f249a0ac200fc2e900e62184936801f0706058cb37820f037a214c47b819e803f49b4142924f1c5e0e84b37820d037a007cbb99720800f01d4042838f0076586c0038f290a0621743cb8029170a33cc0498af8805300ec003838f2c363ca4281885d0f2e02140148b7f19da024c5794029810a0e3c01d961b000e3ca4281885d110a1e5c42b8849105e00a4184890b16f602741e78035012e2de46208b57292234fc20383d500c600f204ec6cf0946071c9508a86806b586c2818309281e2cec38b838d02722df41cd81ac80530e3c01d961b000e3ca4281808510ba1e5c42c928510b61ea401a868d013a03ec577897900ce23949508cc3039205ac0d180291d9102761c7803b2c36001c794850310ae21249e483cf2cc2021442e8797105e39f42188093042223aca07809d15e22bb454f8717071a0e6c57480a5104502766208b571a7e101c1ea809d21c5024e03384fd18c102161c7803b2c36001c794850310b221fc9428857109200d4104813f059e59840bc86cf075e270413b801300c217fc2a797a702ce0be4168403b871e001c01d859509fe2174442885910fe215c4248209027e1b3c05181ad006a00442db85fb2cda1c0405f85cb0ace18d41ff80b7079e45749e38fb5089e05d4a378337057a379a01dc0a3035a001cb75885710ba20bc42487970076021467c8011139a0f4467480d303f60e3c8ae8ca928de2be436592a1038e128a01dc0071d5e001c01d801100622bcc2768067162100ee05196eb10ba221401d81fb0f2e06740d6801112ce16dc2e385c9040602fc0cf80112dd62164416885710920ec40498099013e02dc1e784c901f2114c4bc40938b6e024c80983cf2f7500f601e94d2814706b400381d505360e9c05183cf0022067c05b80be81470cb40fd94a110ba1e5c42b8849278e071c6308210807715d42d985f8800f00ec00380a300d60482051c007007602941f54007800e028c06e832d017e164400884df255e16dc42c97d7105a035c1ff40f58006004a06ec0bf0076019c0518007071e1ac41088aed2dd62164008882d09be16dc06bc40101a70f3c05bd7bb1281028e01d820900ce2be2003c007017d02161c781d504122f8cbde96ea810707744a04007800e00ec008808301a60b3a041c06710ed001e01d8023016e164403082092a7e113c368832d0952065c00895c30b6e137c4b389e510ae218cb3696750b8e17241a387ed0aea0ebc31d91bb0f821e143f080a3000e020c04280872eae173c19940b78492008c1c781fb00ce017406b850710ae21743f6888515f20844475953f15b60d7436880110b6e259c04c85f92cea171c2e4857515de18ec3e087cf001209140bd877d01ea0cca01dc38f006a02dc08b81fb16ae02fc0d68187007607541ac80112b86216c42e87a90f2e03840e481a107ba0f6c10890ff02d605c4009811305d20be49d282f32286572c083403b802200d408b96eb10ba1e5c06e8885097202cc05b80bf035a061c1c78b5703f6027c1d883fd07f650042fc85c5033e15d40d08409034a21c4919880d071200ec7c391e5094a165c24d403b833e0f2408c803b1f19)))) (q (q (ReplayFast.packedGroup 6 0x116004833f00ae1224b98839b2b36050c0e782bb017e018405a80b70ec6054c93782e900a65112004c057016e1a343a8809f0096141c42d885710ba218c3f38899251e1e5c40480e50012018412580b5033a5d4420c80e1000e018c02280fb00ee004c07580a5057608644ac8465025e221c127814d0aee15bc31c85d12c9d011603080b70ea2141c42e8797016a03840318419033a092c1d88857251e216c44c88430d1a0b7c338964d1cee221c12787210ba217540438059046e1a5431a805f0c2a0114ba494e280bf19c4b32846d072e053c3b640598ce2092c05b87510a0e215c424885b108659643fa86350a62011431b861503b611b43af871512ee071426184a104a101163df897d0ef2053c2374009813e03941d880b70ea2141c42e879710ae4a3c42d88991086015c188881d0452011419786710b02596490f87f51396562c07986150a62019402f964d0ade39dc1cb897d1042174405c8008808b45cc04f8057016e1d44283885d0f2e20741488989000e215c417885b107a1a3402c80eb291203ec2148013008a048c051846080b30e341dd93e900fa0e6c1a9404b813e015c05b804b062245cc9af885d0f2e207414880a106a601641978e2f2b360e341dd807c80b34d7c42d88430ea20edc90f87f52b1601f402c8567071a0f32050d17305224d7c42b882f251e216c44c83110ea239dc9f4838d1c5e0cbc338964d243d012e054806100ae02d404f87510d1a02dc982821310b621740ae819111321e5c748841901c20b7c11b86710d2a08ec05082a72fbe012c0ed40a980c2027c3a88057016e0ba40548357260a2d5c42b928f105e39dc8fe93e9046a0aec1c687f51c5e0b7a054c2e9013e018402b80b50e7a01f43a880b7260a216c42b885d11324a3c3cb80e100b208ec05482550e461a742b38082815302dc10c823505761fd4acd82de814709fc26c80fa813f15ec02b85cd016e59fa01bc313006d0266141891303ae0cda039c09b031602fc1068417012d016e1308056806f00dcba74049804e2c7c130876324de0734024876324de07a402b80bb023a016c039809908fa216c42e87e70f2e207416382ab122e086417c949b054a257c136409984c62d947ff820680e70a9c54b940d00c1016e08e876300ae02ec02d803100e60b0c23186c51236000c26e8f271b6501ce08f821b01ee0be4060834909ce115c129826a80b70184a3681db04965f541b94057817e02b402d802700ae036c0658ab10eaa028cbd68b45163e0ba418b95931791015e05180bf00b6015c056807306be16dc05b816512ce263426f872310b6080c3f3863513a22a6c04c8a7f2f5a51ac0e482cc8133015c05f805b00e60d7c2db80b709be080c31a89d112ce1c844f296fb002602641a38a9c81330a3c4c84073815a016c03381ad00e616dc0f98057017e259c4c684df2f5a330c34187230e42216c101809f0132072405989e50fce18d44e880a916720be41658193041651e2054cb1f2df60ba400982ad28f101ce0f980bf0e9606044bf825d10b6217458f87a90f2e0ba46309225243e07241aa81690661016e05180bf00b602a4606875f015a0a5c3aa8aaf00ce5eb45a1925f00e6301c263826e815302b402d8297155e07cc0338935014605944b3898d09be16dc01480d30ada15d439185cb0b8e2fdc42d8cc30d06080c3d48843013e02640e480b3025230141cd816c80af02b402d856701860a5c5578057181a059405140578222016c033829700ae1c545a184c3015102b603080b7015a028c02d833b017e009c21282810b6e259c4c684df04061c8c390885b0c6a27943f3815313a211140a482f9059602ac1518319002502b602d833b017e009c05b80610502028c06585b712ce1c8c4c684df0406054c42d885d0c6a1f9c44289d10bf211140a482cc80bb5bec009405b8146016c0568067017e033c2bd8165019602dc06e95630e46039c555937f10b6226458e85b50b92171c39088df00c601743a796e51ee601cc06480a103b237a42ed80b12ac1039e3af80b712ee18d48ba40dd8986131c95886db155502b602d80cf0af6018418880b726be216cb3f88990fbd016e346805b0052037202dc0ed01ce0ad446f80b7076203e4201857b017e5bacb72955b097202b442d885d0e46171c2e481c901660c1c02d8843110a004c2fc853501d62aa4a138b9708d9039e076874f0af602fc0308311027602ac073844481f303b42bd80b701f20ad49d1842081f3018433d8aa480b70c4417d805a81db0a041af81fb062207d2073c313002605cc26740e5805201f206ecaa117d20ad41e940d7828a327c08040d381da2fa2068cf2d046e08c486a40cf8502019c1af40cb884a019c55840c9888e019c53f40b783f607dc03040a383ca108c11d82b517de019c051822f004e2fc427180a98bba133a051c423017e08ec03381f3056a2fbc01396fb16262fc412d8bc30292064c267409d82a602fc05b82570146027410280a8816f054c05f8fb5033d028e051809d02a604441e38f55017e4e0c73883e681470efc0a980bf0b0a41fc1e383cb04c2027408880a3004e067c00080d1016e01fc1b1821f0ced02de13080a3022a0ce40cf8717013a044401980271eaa02dc3408b0d08d60f7c065898f2a9218ca05bc0070c26013c4d58c7c814702742c4884c813b) (q (ReplayFast.packedGroup 6 0x1c042801f02122184185830d00820202016c3cd269e4dc4087807480473f640118fd921be00b48a890731c6a14bc432404186825bb4b5a8ae480330bfc0034017835a001601880f5053200640208043007a26449d28063000a1ad429f85fd01163e7418f400580c6006407a8299008600f4020889f06ee26441bc800518f6380cb73826107de102c00b87d680c7006407a8299008600f4020889f037a32bc1bc8377025a2c4c2478063057e01e494a948880c7018c12c8981096a211a031d4870cea5774a93404380820de400c80f505320f3402185fd01de01e2021c29906ee00cc1e68063010500ce019813d0f3a09840214083879a0de41bb8299132232bca3f80050c0e063429280ee80c70984a43404d8cca009c333404181ea0a64020803d00320ba40de86b3000d01061e68041033e327c20783e680830f3400c920b290e018cb8892ad253a067c20a851b03ba0dc407e4019808203d414c804d00321ad429f82bf04c20c7c70f9269091d006602680f50532010401e8019000a020c18b811d0f065b9a041c0f500320a64020803d000a0c7c247966302c501de07d80910af6352a026c2e90109011e14c89268087327c2eb404180860ddc02080f5053201da00bd1cd030a005a020c04d00820f340218379009a006407a8299063e020ca5b800b010e4f6c02340878a7e166c012808c810703d400c804d00860a641bc8377000a020c04380a12bba5e1c0858c9f07dd0286adf80a0810f03d400c821b2112179423c408384c2010a002c2a1000a0e543c482ad2406408a002c005046a42a4860404d81ea0a640218377009a01de13080d6809b0f3407a829900860de400c804d062e009c13090b900ee52dc0079209010648f40df807881070a640cf80832d1501de13e811c809b03d400c804306f20a6418f97ff0532098485c80a1292e09f49ed804ba01e0502021c007003203d414c82e90646009c00083cd071a42e41a6834b073e14743fc8b9e80330ec407a8299009601dc01e85f100860de4043804d025a0b54130801901525e1c4bb86bf0a2e0854006800f157616a431080a3014902a614c8043010e00f42f8812d05aa0c5c130801905ae0de405484f1094e060a054c1e726f6357405080a58436463423c40a3872a0c843c4404d810e0de42f886b50cc6258c384804d01461cbc247822b24d20054312843681471ad418f40438be20a6420f80bf0636095c16a822100862d8c013841d09e212bc0bf4063879a4a5415e80f505322d8c66486af00f1012e07a829900960de4096831700c652dc00582612d2603a2031c04b01ea0a64096831705aa0b5c03b803d0e2a09840c1862d0142001427c92ed0601012e15e80f5053201dc01e800700961ad401396d7277d012e0038299007a0ba405182bf028e012c2998915070d012e003804b00c5028e14c871505425b5c27c8ea30af603ea050c00916e1021e071825704b2058203bc3cd290e09841e6920b05aa4a545a68563057a2d8c77780f5053217c40218cc9296e14fc2bc800d001e11d436f819480eb4d3c066406d81f607ac0da40698b160192033c76312350196002909b0055018e07d937d12425efa01bc0bf04022c7c001848f0376062401b405f86f620c4b18404b95be086a00ec31d013a0e9200bc0df002d0046008822f003a03dc10d834f05e9012694f8710808b002414f403f817e00fc022805700920ba402f802706321ad418b8013007a012c1c280fb04724bfc0dc8753036d017e01f8045091d012601f8045091e2c7c02f80ab006a01f404e80490439017e01f813702a6020402f830500a5017e58f802703b60a9c1a880538092004a01fc009017e00fc19f805f00a6004c17682bb02a65d2a029c2e900a5017e004803f067e02fc02f80130632084a02fc03f017e002419f802703b61d8c0228057009602ac58f8035054e01f41a8809d2e964b3c93990ae8097009c0ed82df062e0aec85987e910be02dcace80fa807f02fc0228009007e0a54197802700be052c14682130632012c009403f817e015c05b8067007e009c02f80ab062e01b202fc2e9060a0166009805382a6012201fc057017e011400480b704ca052c02982e92e120294164836d00b207bc01f83ab27e6207202cc0b506c202dc0bb877d0f222072029c045001209940a5805700ce02dc20d4045808a014c94c800680a7018c02f804500ae02dc013930d00ca01a402c83190026014c036c81d0f2e21740e981b712fe09ea034c04500be018c032930d004e015c9ce807d00da02ac1bb873f1e4a08641488069036d01963b1867f05d2016404786c680c7017c0228057016e122407d807d00da4a64003802700c6019417c8291036e02d43a58c8a80cb009c02b80ab06321ad4009803d04720a340db81d31039018e05b804500be122403e806300da009cb80828d24da55540558b1f04e6521c18282c7099a3ddc00986e706fd018e02b881d016a4a646458791000e1c7494797010cdd017e022800900ae02dc14a881d0f2a1e443cb87e7251e217402f868b0a0e0fe448685010e3a001c26188872d021c5410b929f2b4a22ac1fb405f852a029423b824680a70a34029829080b319fc04e80750d8d014e0a4804bab0e03ea022c04b00fa01140cf404b80ae018405a8009067e02dc01a80e10f2e217401388d103b5) (ReplayFast.packedGroup 5 0x54002801100b6002c00c853f009a148429292c90c4600243b1802700f242442058be717320292004c0b501ee00246df4019800a3bc40638019019602ac07b9057215e068c156917d0ef643aa005c01100b6005400f853f01ae002c18785210099007e008800500b65ddc00a80c700ce02441e682d905b602dc0c140198552020200ac031000a004402d801500ea014c7788049010e14a401f801f091e00641bd8ec103d24ac4261802517ce014402782f911ba0112028c3b1015603dc85781a32bce022200cc0871c0a006477883b1015603dc85781a32bce02f422a9167046a42c200fc0870a52007c109404f844a018200fc19f003e01ba024c011002a0014778805300b602cc6b1902729c6012402f80ad00ee035424790b900ca4b72024c0fb1922013a00ac01100b65ddc04283cd002a02ec008805b010a5ddc1e6801501b6123a00ac0050022028c0208241002a014402985610a42145c32f88ed03061d7c02440858022016cbbb80050166019c1e6848f01b65ddc02082411b0201449e7407f9de20bdc03f822f010206a47934069824a020459a80658df60342027c5cd076202ac07b90af178a0ff42ac94008033049459a85b700dd004e02d80118026005c0088019007a4ab436240198022013c0de84c3000e006424c404f802200c40098027002e013c316953f09e2271c0678065259202a2032c2a90219013e05780cd277e0282008c0310026009c00b8063000e0f8c008803b01061b146f38003011a16e471b8587009e0202008c3e3000e018c03a8017002600c40138011013602e40de93a509860194244849906160204027843300d21a0404382e280d302cc22497c480cb00c400b86c52f22021c01683e680230f8c0038017002600c401383b100ca54fc04c84f105ee0042032c06500d20204011401f83ba2f9a009c01300320212009c01f002500ce14c8032809b0a6402640678492019a01bc013049200da01fc249007d01ce0398012808b092402240958532025202bc09700ad00f614c803c8133026400940938532024a004c2490011027e124809e8137026c00940bb8176004a06dc0eb002501e614c807881af0a64a5b407b80f6004a069c2990975033e14c819a819b0a640c740cb85322f62064c3a90025030e0c580128183004c1448056817f015c31480128173015c7388012816f0a64b3140af853202ba05ac29915ad02ce162801281630a6458040adae9e004a054c2992e05028e12496bc81430a646d4409184920a649b1408d8672015a045d2b300ad021e15c801281070adc0094075841e004a031c20d0025010e09a801280830924113401f8062))) (q (ReplayFast.packedGroup 4 0x430780028003002400080050016000c04e856700b608b404185290019002e005800100060074002809d018e14f4a0e9041001e02546db805503ae073c053400d807e5d1c06c400b801200140018001013a08b43d380c7078e002c06d807b00be49349d284f70095002e11680c71ac65812004c0010afe000a002c0050006183c0018111000a000404e80c70a7a08b400e941d0716003c1f38db703be0152002c00300020274004800b00ea018c3d3838b20820f8c05f83e70772155c43081df020a0012005c00300020274116400980060444000809d018e01d4031822d0f4e0e2c82083e3017e0f9c2ab80c110c237f40ef8005aa160352000c0010006054c00183c70006000407a941d001e00341168379082214f4bb7831d0f4e163c545943d29b61f5c663976b23ed0006001976f0006163c17480f516c61af49e28021047a0af405b8001109601b2001c0310022002c1008009000600f401940038022002c100800900ba010c002805b1a861ca40098003006e123c90397c311b248041d08953090e1fdc12040138022002c02e80052fbe002402180750076020c01683cd0a5201a406a839b033d002e004802f0012458c004803b002200140058b4b09ee01fa005c0050012004c03189d524520c3c06480408013001400880c50062) (q (ReplayFast.packedGroup 3 0x454486f80230ace183c01c80f6800b00141f18007000200c40018009005600d401380f100c6002c08882dd2ec2015c37f83b90172130c0619336801700040188003001200ac01a8005000e009c078807d0e92341c403885f07c6517c03880730b86008c23e94d8801300c40018001005200246c383050162024c013808f151201ac0784009800200a400480f1004e057c8bf400980520004004805b000a01f404f855302360da2004c00722fe2b34185809923be2b72002c0590007000400b801b011e5d7408883e306fa5dbc07a81b12ebe015c01394e70aae022c0ef8caf2db6493402385c303d9000600181110016) (ReplayFast.packedGroup 1 0x62000c004802b000200d41d18027000a03c40038b1f01a5001e018802b000e0f8c1ad834d1fb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36768 : (runProg 6 (evenMask 217) (s36768,get4 s36768 0) p36768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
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
  intro h20 h34 h44 h48 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36768 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z7012 u70 70),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R Z4759 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1948 u40 40),(R Z5493 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2891 104),Z6242,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z194,Z3826,(R Z7158 u44 44),Z194⟩,⟨Z1260,(R Z4907 u76 76),Z1260,Z1260⟩,⟨Z2237,Z5614,Z2237,Z2237⟩,⟨(R u127 Z3051 127),Z6490,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4120 u76 76),(R (R (R Z7481 u44 44) u85 85) u118 118),(R u65 Z437 65)⟩,⟨Z1406,(R Z5019 u76 76),Z1406,Z1406⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R Z5754 u102 102) u106 106),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3198,(R (R Z6726 u44 44) u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),Z4544,(R Z7702 u94 94),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5145,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,Z6000,Z2668,Z2668⟩,⟨Z3341,Z6873,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R (R Z7036 u70 70) u118 118),Z35⟩,⟨Z960,Z4815,Z960,Z960⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5523 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6298 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z262,Z3866,(R (R Z7296 u85 85) u94 94),Z262⟩,⟨Z1294,(R Z4956 u76 76),Z1294,Z1294⟩,⟨(R Z2318 u47 47),(R Z5654 u102 102),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3099,Z6580,Z3099,Z3099⟩⟩,⟨⟨Z474,Z4320,(R (R Z7586 u94 94) u118 118),Z474⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5039 u76 76) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),(R Z5795 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),(R Z6768 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z686,(R Z4604 u102 102),(R Z7727 u94 94),Z686⟩,⟨Z1800,(R Z5172 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2712 49),(R (R Z6044 u70 70) u85 85),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3417,(R (R Z6896 u44 44) u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R Z7096 u94 94),(R u1 Z103 1)⟩,⟨(R Z1044 u22 22),(R Z4840 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2121,Z5549,Z2121,Z2121⟩,⟨Z2978,Z6402,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R Z7352 u94 94),(R u15 Z320 15)⟩,⟨Z1330,(R Z4974 u76 76),Z1330,Z1330⟩,⟨Z2347,(R Z5692 u106 106),Z2347,Z2347⟩,⟨Z3119,(R Z6656 u44 44),Z3119,Z3119⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4380,Z7631,(R (R Z511 u76 76) u106 106)⟩,⟨Z1503,Z5099,Z1503,Z1503⟩,⟨Z2594,(R Z5844 u106 106),Z2594,Z2594⟩,⟨(R u127 Z3261 127),Z6817,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4672 u106 106),(R Z7806 u118 118),(R u15 Z727 15)⟩,⟨(R u104 Z1851 104),Z5432,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2778 u22 22),(R (R Z6094 u70 70) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3465,(R (R Z6940 u70 70) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z150,Z3763,Z7117,Z150⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4866,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2159 u44 44),Z5584,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3013,Z6446,Z3013,Z3013⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4064 u76 76),(R Z7426 u85 85),(R (R Z378 u24 24) u40 40)⟩,⟨Z1389,(R (R Z4995 u76 76) u106 106),Z1389,Z1389⟩,⟨(R u48 Z2363 48),(R Z5724 u102 102),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3163 127),Z6698,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z568,Z4472,(R Z7665 u118 118),Z568⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5124,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R Z5954 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),(R (R Z6837 u94 94) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4740 u76 76),(R Z7842 u118 118),(R u79 Z753 79)⟩,⟨Z1917,Z5462,Z1917,Z1917⟩,⟨(R u127 Z2841 127),Z6138,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3561,(R (R Z6977 u44 44) u70 70),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3619,(R (R Z7022 u44 44) u70 70),(R (R u1 Z18 1) u33 33)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4767,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),Z5506,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),(R Z6250 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,Z7162,(R u1 Z201 1)⟩,⟨Z1267,(R Z4911 u76 76),Z1267,Z1267⟩,⟨Z2276,(R Z5623 u102 102),Z2276,Z2276⟩,⟨(R u127 Z3062 127),(R Z6504 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4144,(R Z7487 u85 85),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5023 u76 76) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2509 49),(R Z5760 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3209,(R Z6730 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z648 79),Z4560,(R (R Z7707 u44 44) u94 94),(R u79 Z648 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5150 u106 106),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2687,Z6016,Z2687,Z2687⟩,⟨Z3375,(R Z6877 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R Z7063 u44 44),(R u1 Z40 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4819 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2083,Z5532,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R (R Z6306 u85 85) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3875,(R Z7321 u94 94),(R Z271 u22 22)⟩,⟨Z1301,(R Z4960 u76 76),Z1301,Z1301⟩,⟨Z2328,Z5662,Z2328,Z2328⟩,⟨Z3107,(R Z6594 u118 118),Z3107,Z3107⟩⟩,⟨⟨Z481,(R Z4336 u102 102),Z7604,Z481⟩,⟨Z1456,(R Z5046 u76 76),Z1456,Z1456⟩,⟨(R u113 Z2537 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),Z6776,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,(R Z4620 u102 102),(R Z7731 u94 94),Z691⟩,⟨Z1813,(R Z5177 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2743 113),(R Z6056 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3434,(R Z6919 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7102 u44 44),(R u65 Z117 65)⟩,⟨Z1129,Z4849,Z1129,Z1129⟩,⟨(R Z2133 u106 106),(R Z5554 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2986,Z6414,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z340 79),Z4005,Z7387,(R u79 Z340 79)⟩,⟨Z1343,(R Z4979 u76 76),Z1343,Z1343⟩,⟨(R u48 Z2351 48),Z5707,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3123,(R Z6668 u118 118),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z518 15),Z4412,(R Z7637 u94 94),(R u15 Z518 15)⟩,⟨Z1510,Z5103,Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R Z5851 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),Z6823,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4692,(R Z7813 u118 118),(R u15 Z735 15)⟩,⟨(R u104 Z1862 104),Z5442,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2811 63),Z6106,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3517,(R (R Z6960 u70 70) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z3769,(R Z7124 u94 94),Z159⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4873 u102 102),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5589 u102 102),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R Z3017 u106 106),Z6458,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4076 u76 76),(R (R Z7432 u85 85) u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1394,(R Z5002 u76 76),Z1394,Z1394⟩,⟨Z2368,Z5731,Z2368,Z2368⟩,⟨Z3175,Z6706,Z3175,Z3175⟩⟩,⟨⟨Z586,Z4492,(R Z7676 u118 118),Z586⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5128,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,Z5968,Z2652,Z2652⟩,⟨Z3317,Z6852,Z3317,Z3317⟩⟩,⟨⟨Z758,(R (R Z4744 u76 76) u106 106),(R (R Z7846 u44 44) u118 118),Z758⟩,⟨(R Z1922 u102 102),Z5471,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6150 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3578,(R Z6981 u70 70),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R (R Z7028 u44 44) u70 70),(R u65 Z23 65)⟩,⟨(R u86 (R u82 Z909 82) 86),(R Z4804 u102 102),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u104 Z2010 104),Z5510,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2914 49),Z6272,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R Z7166 u44 44),(R u65 Z233 65)⟩,⟨(R Z1283 u81 81),(R Z4915 u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5636 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3082,(R Z6520 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z455,(R Z4156 u102 102),(R Z7573 u44 44),Z455⟩,⟨(R u20 Z1414 20),(R (R Z5028 u76 76) u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2518 49),(R Z5772 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3226 u94 94),Z6739,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4584,(R Z7719 u94 94),(R u79 Z659 79)⟩,⟨Z1783,(R (R Z5158 u102 102) u106 106),Z1783,Z1783⟩,⟨(R Z2696 u84 84),(R Z6024 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3392,Z6882,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3682,(R Z7070 u85 85),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u20 Z978 20),Z4826,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2090,Z5536,Z2090,Z2090⟩,⟨(R u113 Z2958 113),(R Z6328 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3881,Z7337,(R u15 Z302 15)⟩,⟨(R u82 Z1316 82),(R Z4965 u76 76),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2338,(R Z5672 u102 102),Z2338,Z2338⟩,⟨Z3111,Z6608,Z3111,Z3111⟩⟩,⟨⟨Z485,Z4352,(R Z7621 u118 118),Z485⟩,⟨Z1471,(R Z5054 u76 76),Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R Z5810 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4640,(R (R Z7789 u44 44) u118 118),Z704⟩,⟨Z1818,Z5192,Z1818,Z1818⟩,⟨Z2761,(R Z6078 u70 70),Z2761,Z2761⟩,⟨Z3452,(R Z6926 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,Z7106,(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),Z4853,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2143,(R Z5559 u106 106),Z2143,Z2143⟩,⟨Z2991,Z6428,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z346 79),(R Z4024 u106 106),Z7392,(R u79 Z346 79)⟩,⟨Z1370,(R (R Z4984 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2355,Z5715,Z2355,Z2355⟩,⟨(R u63 Z3128 63),(R Z6680 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4432,(R (R Z7641 u94 94) u118 118),(R u15 Z531 15)⟩,⟨Z1519,(R Z5108 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2610 49),Z5866,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6827 u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4724,(R Z7833 u44 44),(R u79 Z744 79)⟩,⟨Z1873,Z5453,Z1873,Z1873⟩,⟨(R u63 Z2821 63),Z6118,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3536,(R Z6967 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z174,Z3794,(R Z7140 u44 44),Z174⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4883 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2217,Z5598,Z2217,Z2217⟩,⟨(R u63 Z3024 63),Z6472,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4088 u76 76) u102 102),(R (R Z7440 u85 85) u94 94),(R u1 Z414 1)⟩,⟨Z1398,(R Z5006 u76 76),Z1398,Z1398⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5736 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3186,(R Z6715 u70 70),Z3186,Z3186⟩⟩,⟨⟨(R Z590 u44 44),Z4516,(R (R Z7680 u44 44) u118 118),(R Z590 u44 44)⟩,⟨Z1629,Z5136,Z1629,Z1629⟩,⟨(R u20 Z2657 20),Z5980,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3321,(R Z6858 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4749 u76 76),Z7850,(R u48 (R u15 Z762 15) 48)⟩,⟨(R u34 Z1931 34),(R Z5480 u102 102),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2860,Z6158,Z2860,Z2860⟩,⟨Z3593,(R (R Z6988 u70 70) u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R (R Z7032 u70 70) u118 118),(R u65 Z28 65)⟩,⟨(R u20 Z922 20),Z4811,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2066 104),Z5519,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2926 49),(R Z6286 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z251,Z3860,(R Z7170 u118 118),Z251⟩,⟨Z1288,(R Z4952 u76 76),Z1288,Z1288⟩,⟨Z2303,Z5650,Z2303,Z2303⟩,⟨(R Z3094 u44 44),(R (R Z6528 u94 94) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z463,Z4172,(R Z7579 u94 94),Z463⟩,⟨Z1433,(R Z5034 u76 76),Z1433,Z1433⟩,⟨(R u113 Z2526 113),Z5788,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),Z6745,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,(R (R Z4596 u102 102) u106 106),(R (R Z7723 u44 44) u94 94),Z676⟩,⟨(R Z1789 u33 33),(R Z5164 u102 102),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2700,(R Z6032 u70 70),Z2700,Z2700⟩,⟨Z3397,(R Z6889 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3697,(R Z7079 u85 85),(R u1 Z90 1)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z4835,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2102,Z5541,Z2102,Z2102⟩,⟨Z2968,(R Z6338 u85 85),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z314 15),Z3886,(R (R Z7348 u44 44) u94 94),(R u15 Z314 15)⟩,⟨(R u82 Z1323 82),(R Z4969 u76 76),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2342,(R Z5678 u102 102),Z2342,Z2342⟩,⟨Z3115,(R Z6624 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4368,(R (R Z7625 u44 44) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5089,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z5820 u106 106),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3257 127),Z6806,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4656 u106 106),(R Z7794 u118 118),(R Z720 u94 94)⟩,⟨(R u34 Z1834 34),(R Z5424 u106 106),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2774,(R Z6086 u70 70),Z2774,Z2774⟩,⟨Z3458,(R Z6931 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z7113 u44 44),Z141⟩,⟨(R u88 Z1162 88),Z4858,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u34 Z2153 34),(R Z5569 u106 106),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3002,Z6438,Z3002,Z3002⟩⟩,⟨⟨Z364,Z4040,(R Z7417 u85 85),Z364⟩,⟨Z1381,(R Z4990 u76 76),Z1381,Z1381⟩,⟨(R u48 Z2359 48),(R Z5719 u102 102),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3152 127),(R Z6688 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4448,(R Z7658 u118 118),(R u79 Z556 79)⟩,⟨(R Z1526 u22 22),Z5115,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2624 113),Z5918,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6833 u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4736 u76 76),(R Z7838 u118 118),(R u79 Z748 79)⟩,⟨(R Z1896 u33 33),(R Z5457 u106 106),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2829,(R Z6125 u94 94),Z2829,Z2829⟩,⟨Z3553,(R (R Z6971 u70 70) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3816,(R Z7147 u44 44),(R Z190 u84 84)⟩,⟨Z1251,Z4891,Z1251,Z1251⟩,⟨Z2224,Z5605,Z2224,Z2224⟩,⟨(R u63 Z3037 63),Z6478,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4104 u76 76),(R Z7462 u85 85),(R u1 Z423 1)⟩,⟨(R u20 Z1402 20),(R Z5011 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5746,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,(R (R Z6720 u70 70) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R Z4525 u106 106),(R Z7685 u118 118),(R u15 Z622 15)⟩,⟨(R u88 Z1650 88),Z5140,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2664,(R Z5986 u94 94),Z2664,Z2664⟩,⟨Z3325,(R Z6869 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z766 15),Z4755,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z1941 34),(R Z5488 u106 106),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6166,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3603,(R Z7006 u70 70),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7013 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R Z4761 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z5496,Z1977,Z1977⟩,⟨(R u88 Z2892 88),Z6244,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z195 1),Z3828,Z7159,(R u1 Z195 1)⟩,⟨Z1262,(R Z4908 u76 76),Z1262,Z1262⟩,⟨Z2238,(R (R Z5618 u102 102) u106 106),Z2238,Z2238⟩,⟨(R u127 Z3056 127),Z6492,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4132,(R (R Z7482 u44 44) u85 85),(R u65 Z440 65)⟩,⟨Z1407,(R Z5020 u76 76),Z1407,Z1407⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z5755 u102 102),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3200,(R Z6727 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),Z4545,(R (R Z7703 u94 94) u118 118),(R u79 Z645 79)⟩,⟨(R u34 Z1723 34),Z5146,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2678,Z6006,Z2678,Z2678⟩,⟨Z3352,(R Z6874 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,Z7055,(R u1 Z36 1)⟩,⟨Z961,Z4816,Z961,Z961⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5525 u106 106),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u113 Z2943 113),(R Z6300 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3868,(R (R Z7305 u85 85) u118 118),(R Z268 u22 22)⟩,⟨Z1295,(R (R Z4957 u76 76) u102 102),Z1295,Z1295⟩,⟨(R Z2319 u47 47),(R Z5656 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3100,(R Z6584 u44 44),Z3100,Z3100⟩⟩,⟨⟨Z475,Z4324,(R Z7587 u94 94),Z475⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5040 u76 76) u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2532 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),Z6770,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z688,(R Z4612 u102 102),(R (R Z7728 u94 94) u118 118),Z688⟩,⟨Z1808,(R Z5173 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2713 49),(R Z6050 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3418,(R Z6897 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7098,(R u1 Z104 1)⟩,⟨(R Z1045 u22 22),(R Z4842 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2122,Z5550,Z2122,Z2122⟩,⟨Z2979,Z6404,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z328 79),Z3993,Z7367,(R u79 Z328 79)⟩,⟨(R u82 Z1334 82),(R Z4976 u76 76),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2348,Z5701,Z2348,Z2348⟩,⟨Z3120,Z6660,Z3120,Z3120⟩⟩,⟨⟨Z512,(R Z4396 u106 106),(R Z7632 u118 118),Z512⟩,⟨Z1504,Z5100,Z1504,Z1504⟩,⟨(R u49 Z2595 49),(R Z5845 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3263 127),(R Z6818 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4676,(R Z7809 u44 44),(R u15 Z728 15)⟩,⟨Z1852,(R Z5434 u102 102),Z1852,Z1852⟩,⟨(R Z2779 u22 22),(R (R Z6096 u70 70) u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3467,(R (R (R Z6941 u44 44) u70 70) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3764,(R Z7119 u94 94),(R u20 Z153 20)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4867,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2189,Z5585,Z2189,Z2189⟩,⟨(R Z3014 u106 106),Z6448,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4068 u76 76),(R Z7428 u85 85),(R (R Z379 u24 24) u40 40)⟩,⟨Z1390,(R Z4999 u76 76),Z1390,Z1390⟩,⟨(R u48 Z2364 48),(R Z5725 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3164 127),Z6700,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z576,(R Z4480 u102 102),(R Z7673 u44 44),Z576⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5125,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),(R Z5956 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),(R Z6838 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4741 u76 76),(R Z7843 u44 44),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),Z5463,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6140,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3569,(R Z6978 u70 70),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7024 u70 70),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4799,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),Z5507,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6252 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z206 1),Z3832,(R Z7163 u44 44),(R u1 Z206 1)⟩,⟨Z1268,(R (R Z4912 u76 76) u102 102),Z1268,Z1268⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5624 u102 102),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3063 127),(R Z6512 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4145,(R (R Z7488 u85 85) u118 118),(R u65 Z449 65)⟩,⟨(R u20 Z1411 20),(R (R Z5024 u76 76) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2510 49),Z5763,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3215,Z6735,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),(R Z4564 u106 106),(R Z7709 u94 94),(R u79 Z656 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5154,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2690,Z6018,Z2690,Z2690⟩,⟨Z3376,Z6878,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3670,Z7064,(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z966 u81 81) u84 84),Z4823,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2084,(R Z5533 u102 102),Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R (R Z6308 u85 85) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3878,(R Z7330 u118 118),(R Z272 u22 22)⟩,⟨Z1304,(R Z4961 u76 76),Z1304,Z1304⟩,⟨Z2329,(R Z5663 u102 102),Z2329,Z2329⟩,⟨Z3108,(R Z6596 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z482,Z4340,Z7606,Z482⟩,⟨Z1464,(R Z5048 u76 76),Z1464,Z1464⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5801 u102 102) u106 106),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3250 127),(R Z6777 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,(R Z4624 u106 106),(R (R Z7732 u94 94) u118 118),Z693⟩,⟨Z1814,Z5186,Z1814,Z1814⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6058 u70 70) u94 94),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3436,(R Z6920 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7103,(R u65 Z118 65)⟩,⟨Z1141,(R Z4850 u102 102),Z1141,Z1141⟩,⟨(R Z2134 u106 106),(R Z5556 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2987,Z6416,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z341 79),Z4008,(R Z7388 u44 44),(R u79 Z341 79)⟩,⟨Z1364,(R Z4980 u76 76),Z1364,Z1364⟩,⟨(R u48 Z2352 48),(R Z5708 u102 102),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3124,Z6670,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),Z4420,(R (R Z7638 u44 44) u94 94),(R u15 Z519 15)⟩,⟨Z1512,Z5104,Z1512,Z1512⟩,⟨(R u49 Z2606 49),(R Z5852 u106 106),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6824 u44 44),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4700,Z7814,(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 Z1863 104),Z5443,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2814 63),Z6108,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3521,(R Z6962 u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3771,(R Z7125 u94 94),(R u20 Z160 20)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4874 u102 102),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5590,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3018,Z6460,Z3018,Z3018⟩⟩,⟨⟨Z406,(R Z4077 u76 76),(R Z7433 u85 85),Z406⟩,⟨Z1395,(R (R Z5003 u76 76) u102 102),Z1395,Z1395⟩,⟨Z2384,(R Z5732 u106 106),Z2384,Z2384⟩,⟨Z3177,Z6708,Z3177,Z3177⟩⟩,⟨⟨(R Z587 u44 44),Z4504,Z7677,(R Z587 u44 44)⟩,⟨Z1606,(R Z5129 u102 102),Z1606,Z1606⟩,⟨Z2653,(R Z5970 u85 85),Z2653,Z2653⟩,⟨Z3318,(R Z6854 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z759 15),(R Z4745 u76 76),(R Z7847 u44 44),(R u15 Z759 15)⟩,⟨Z1923,(R (R Z5474 u102 102) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6152 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3579,(R (R Z6983 u70 70) u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R (R (R Z7029 u44 44) u70 70) u118 118),(R u65 Z24 65)⟩,⟨(R u82 Z910 82),Z4805,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z2029,(R Z5512 u102 102),Z2029,Z2029⟩,⟨(R u49 Z2917 49),(R Z6276 u44 44),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3849,Z7167,(R u65 Z238 65)⟩,⟨(R Z1285 u81 81),(R Z4918 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5637 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3086,(R Z6521 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z459,Z4160,Z7575,Z459⟩,⟨Z1421,(R (R Z5029 u76 76) u106 106),Z1421,Z1421⟩,⟨(R u49 Z2522 49),(R Z5773 u106 106),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6742,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4588,(R Z7720 u94 94),(R u79 Z660 79)⟩,⟨Z1785,(R Z5160 u102 102),Z1785,Z1785⟩,⟨(R Z2697 u84 84),Z6026,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3393,(R Z6883 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3684,(R (R Z7071 u85 85) u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u20 Z979 20),Z4827,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2095,Z5537,Z2095,Z2095⟩,⟨Z2961,(R (R Z6330 u44 44) u85 85),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z305 15),Z3882,(R Z7338 u44 44),(R u15 Z305 15)⟩,⟨Z1317,(R Z4966 u76 76),Z1317,Z1317⟩,⟨Z2339,(R (R Z5673 u102 102) u106 106),Z2339,Z2339⟩,⟨Z3112,(R Z6612 u44 44),Z3112,Z3112⟩⟩,⟨⟨Z491,Z4360,Z7622,Z491⟩,⟨Z1473,(R Z5055 u76 76),Z1473,Z1473⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5814 u102 102),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3254 127),(R (R Z6788 u44 44) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,Z4644,(R Z7790 u44 44),Z710⟩,⟨(R u34 Z1821 34),Z5420,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2764,(R Z6080 u70 70),Z2764,Z2764⟩,⟨Z3454,(R (R Z6927 u44 44) u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R Z7107 u94 94),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z4854,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u34 Z2144 34),Z5563,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2992,(R Z6430 u44 44),Z2992,Z2992⟩⟩,⟨⟨Z349,Z4028,(R Z7395 u118 118),Z349⟩,⟨Z1371,(R Z4986 u76 76),Z1371,Z1371⟩,⟨Z2356,Z5716,Z2356,Z2356⟩,⟨(R u63 Z3138 63),(R (R Z6682 u44 44) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4436 u102 102),(R Z7642 u94 94),(R u79 Z550 79)⟩,⟨(R Z1521 u22 22),Z5112,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2621 113),Z5872,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),Z6828,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4728,(R (R Z7835 u44 44) u118 118),(R u79 Z745 79)⟩,⟨Z1885,Z5454,Z1885,Z1885⟩,⟨(R u63 Z2823 63),Z6120,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3538,(R Z6968 u70 70),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z180,Z3810,Z7142,Z180⟩,⟨Z1235,(R Z4886 u106 106),Z1235,Z1235⟩,⟨Z2218,(R Z5599 u102 102),Z2218,Z2218⟩,⟨(R u63 Z3025 63),(R Z6473 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R (R Z7441 u85 85) u94 94),(R u1 Z415 1)⟩,⟨(R u20 Z1399 20),(R Z5007 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5737 u106 106),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3188,(R (R Z6716 u70 70) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R Z591 u44 44),(R Z4517 u102 102),(R Z7681 u44 44),(R Z591 u44 44)⟩,⟨(R Z1630 u24 24),Z5137,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2658,Z5982,Z2658,Z2658⟩,⟨Z3322,Z6860,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z763 15),(R Z4750 u76 76),(R Z7851 u118 118),(R u15 Z763 15)⟩,⟨Z1932,(R Z5481 u106 106),Z1932,Z1932⟩,⟨Z2870,Z6160,Z2870,Z2870⟩,⟨Z3595,(R (R Z6989 u70 70) u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7033 u70 70),(R u65 Z30 65)⟩,⟨(R u20 Z924 20),Z4812,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 Z2075 104),Z5520,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2927 49),(R Z6288 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z256,Z3861,Z7171,Z256⟩,⟨Z1289,(R Z4953 u76 76),Z1289,Z1289⟩,⟨Z2312,Z5651,Z2312,Z2312⟩,⟨(R Z3095 u44 44),(R Z6530 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z466,Z4180,(R (R Z7583 u44 44) u94 94),Z466⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5035 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),(R (R Z5789 u102 102) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3233 63),(R Z6746 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z679,(R Z4597 u102 102),(R (R Z7724 u44 44) u94 94),Z679⟩,⟨Z1796,(R Z5165 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2701 49),(R Z6038 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3399,(R (R Z6890 u70 70) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R (R Z7080 u85 85) u118 118),(R u1 Z91 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z4836,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2104 u33 33),(R Z5542 u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2971,(R (R Z6344 u85 85) u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z315 15),Z3934,(R Z7349 u94 94),(R u15 Z315 15)⟩,⟨Z1324,(R (R Z4970 u76 76) u102 102),Z1324,Z1324⟩,⟨Z2343,(R Z5679 u102 102),Z2343,Z2343⟩,⟨Z3116,Z6626,Z3116,Z3116⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4372,(R Z7626 u44 44),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),Z5091,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2569 113),(R Z5822 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3258 127),(R Z6807 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4661 u106 106),Z7795,(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5428,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2775 u22 22),(R Z6088 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3460,(R (R Z6933 u70 70) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3760,Z7114,Z146⟩,⟨(R u88 Z1165 88),(R Z4859 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u34 Z2154 34),(R Z5570 u106 106),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3004,Z6440,Z3004,Z3004⟩⟩,⟨⟨(R Z375 u40 40),Z4044,(R (R Z7418 u44 44) u85 85),(R Z375 u40 40)⟩,⟨Z1382,(R Z4991 u76 76),Z1382,Z1382⟩,⟨(R u48 Z2360 48),(R Z5720 u102 102),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3153 127),Z6690,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4452,Z7659,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5116,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z5922,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),(R (R Z6834 u44 44) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4737 u76 76),Z7839,(R u79 Z749 79)⟩,⟨Z1911,Z5458,Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6126 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3557,(R Z6973 u70 70),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3817,Z7149,(R (R Z191 u76 76) u84 84)⟩,⟨Z1254,Z4901,Z1254,Z1254⟩,⟨Z2225,Z5606,Z2225,Z2225⟩,⟨(R u127 Z3045 127),Z6482,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4109 u76 76),(R Z7467 u85 85),(R u1 Z424 1)⟩,⟨(R u20 Z1403 20),(R (R Z5012 u76 76) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5750,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3195,(R Z6722 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),(R Z4528 u106 106),Z7686,(R u15 Z630 15)⟩,⟨(R Z1655 u94 94),(R Z5141 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u20 Z2665 20),(R Z5988 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3326,Z6870,Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4756,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u34 Z1942 34),(R Z5489 u106 106),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6168,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3604,(R Z7008 u70 70),Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R (R Z7014 u70 70) u118 118),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4762,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5497,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6246,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z199 1),Z3829,Z7160,(R u1 Z199 1)⟩,⟨Z1264,(R Z4909 u76 76),Z1264,Z1264⟩,⟨Z2240,(R Z5619 u102 102),Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R Z6498 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4136,(R Z7485 u85 85),(R u65 Z441 65)⟩,⟨(R u20 Z1408 20),(R (R Z5021 u76 76) u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z5758 u102 102),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3201,(R Z6728 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),Z4548,(R Z7704 u94 94),(R u79 Z646 79)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5147,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2681,Z6008,Z2681,Z2681⟩,⟨Z3372,(R Z6875 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R Z7057 u94 94),(R u1 Z37 1)⟩,⟨Z963,(R Z4817 u102 102),Z963,Z963⟩,⟨(R (R u104 Z2081 104) u112 112),Z5529,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2946 113),(R Z6302 u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z269,Z3873,(R Z7306 u85 85),Z269⟩,⟨Z1298,(R Z4958 u76 76),Z1298,Z1298⟩,⟨Z2326,Z5660,Z2326,Z2326⟩,⟨Z3101,Z6588,Z3101,Z3101⟩⟩,⟨⟨Z478,Z4328,(R Z7600 u44 44),Z478⟩,⟨Z1447,(R (R Z5041 u76 76) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6774 u44 44),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z689,(R Z4613 u102 102),(R Z7729 u94 94),Z689⟩,⟨Z1809,(R Z5175 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z6052 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3420,(R (R Z6899 u70 70) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z7099,(R u65 Z115 65)⟩,⟨(R Z1046 u22 22),Z4846,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2130 u106 106),(R (R Z5552 u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2981,(R Z6405 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z331 79),Z4000,(R Z7375 u118 118),(R u79 Z331 79)⟩,⟨(R Z1337 u94 94),(R Z4977 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u48 Z2349 48),Z5705,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3121,Z6662,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z513 15),Z4400,(R Z7634 u94 94),(R u15 Z513 15)⟩,⟨Z1506,Z5101,Z1506,Z1506⟩,⟨(R u49 Z2596 49),(R Z5846 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3264,Z6820,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),Z4684,(R (R Z7810 u44 44) u118 118),(R u15 Z731 15)⟩,⟨Z1853,(R Z5436 u106 106),Z1853,Z1853⟩,⟨Z2806,(R Z6098 u70 70),Z2806,Z2806⟩,⟨Z3508,(R (R Z6945 u70 70) u85 85),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3765,(R Z7120 u94 94),(R u20 Z155 20)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4869 u102 102) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2204,Z5586,Z2204,Z2204⟩,⟨(R Z3015 u106 106),(R Z6450 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4072 u76 76),(R (R Z7429 u44 44) u85 85),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1392,(R Z5000 u76 76),Z1392,Z1392⟩,⟨Z2365,Z5729,Z2365,Z2365⟩,⟨(R u127 Z3165 127),(R Z6702 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z577,Z4484,Z7674,Z577⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5126,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z5958,Z2645,Z2645⟩,⟨(R u127 Z3299 127),Z6850,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4742 u76 76) u102 102),(R (R Z7844 u44 44) u118 118),(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),(R Z5464 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z6146,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3572,(R Z6979 u70 70),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7026 u70 70),(R u65 Z20 65)⟩,⟨(R u86 (R u82 Z907 82) 86),Z4800,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u104 Z2007 104),Z5508,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6260,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z211 1),Z3842,(R Z7164 u44 44),(R u1 Z211 1)⟩,⟨Z1273,(R Z4913 u76 76),Z1273,Z1273⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5631,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3071,(R (R Z6514 u44 44) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4148,(R Z7567 u94 94),(R u65 Z450 65)⟩,⟨(R u20 Z1412 20),(R (R Z5026 u76 76) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2515 49),(R Z5769 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3224 u118 118),Z6736,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4568,(R (R Z7710 u94 94) u118 118),(R u79 Z657 79)⟩,⟨Z1765,Z5156,Z1765,Z1765⟩,⟨Z2694,Z6020,Z2694,Z2694⟩,⟨Z3378,(R Z6879 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3672,Z7067,(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z967 u81 81) u84 84),Z4824,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2086,Z5534,Z2086,Z2086⟩,⟨(R u113 Z2955 113),(R Z6314 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3879,Z7331,(R Z273 u22 22)⟩,⟨Z1307,(R Z4963 u76 76),Z1307,Z1307⟩,⟨Z2330,Z5669,Z2330,Z2330⟩,⟨Z3109,Z6598,Z3109,Z3109⟩⟩,⟨⟨Z483,(R Z4344 u106 106),(R Z7610 u118 118),Z483⟩,⟨Z1465,(R Z5049 u76 76),Z1465,Z1465⟩,⟨Z2541,(R Z5802 u102 102),Z2541,Z2541⟩,⟨(R u127 Z3251 127),Z6778,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,Z4628,(R Z7787 u44 44),Z694⟩,⟨Z1815,Z5190,Z1815,Z1815⟩,⟨Z2755,(R (R Z6060 u70 70) u94 94),Z2755,Z2755⟩,⟨Z3437,(R (R Z6921 u70 70) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7104,(R u65 Z126 65)⟩,⟨Z1148,Z4851,Z1148,Z1148⟩,⟨Z2135,(R Z5557 u102 102),Z2135,Z2135⟩,⟨Z2989,Z6418,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z343 79),Z4012,(R Z7389 u44 44),(R u79 Z343 79)⟩,⟨Z1366,(R Z4981 u76 76),Z1366,Z1366⟩,⟨Z2353,(R Z5710 u106 106),Z2353,Z2353⟩,⟨(R u63 Z3125 63),Z6672,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4424,(R Z7639 u94 94),(R u15 Z524 15)⟩,⟨Z1513,Z5105,Z1513,Z1513⟩,⟨(R u49 Z2607 49),Z5860,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3268 63),Z6825,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4704,(R Z7815 u118 118),(R u79 Z742 79)⟩,⟨(R Z1868 u98 98),(R Z5445 u102 102),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u63 Z2815 63),(R Z6110 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3524,(R Z6965 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3773,(R (R Z7126 u94 94) u118 118),(R u20 Z161 20)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4875 u102 102),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5595,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3019 63),Z6462,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4080 u76 76),(R (R Z7436 u85 85) u94 94),(R u1 Z408 1)⟩,⟨(R u20 Z1396 20),(R Z5004 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z5733 u106 106),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3182,(R Z6712 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R Z588 u44 44),Z4508,(R Z7678 u44 44),(R Z588 u44 44)⟩,⟨(R Z1627 u24 24),(R Z5131 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u20 Z2654 20),(R Z5972 u85 85),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3319,Z6855,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z760 15),(R Z4746 u76 76),(R (R Z7848 u44 44) u118 118),(R u15 Z760 15)⟩,⟨(R u34 Z1929 34),(R Z5478 u102 102),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2855,Z6154,Z2855,Z2855⟩,⟨Z3589,(R (R Z6984 u70 70) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7030 u44 44) u70 70),(R u65 Z25 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4806 u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 Z2062 104),(R Z5514 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2920 49),Z6280,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3854,(R Z7168 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1286 u81 81),(R Z4919 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2295,Z5640,Z2295,Z2295⟩,⟨(R Z3092 u44 44),(R Z6522 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z460,(R Z4164 u106 106),(R Z7576 u118 118),Z460⟩,⟨Z1424,(R Z5031 u76 76),Z1424,Z1424⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5786,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6743 u44 44),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z669,(R Z4592 u102 102),(R (R Z7721 u94 94) u118 118),Z669⟩,⟨(R Z1787 u33 33),(R Z5162 u102 102),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2698 u84 84),Z6028,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3394,(R (R Z6886 u70 70) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R Z7074 u85 85),Z88⟩,⟨(R u20 Z980 20),(R Z4829 u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2096,Z5539,Z2096,Z2096⟩,⟨Z2965,(R (R Z6332 u44 44) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z3883,(R Z7341 u118 118),(R u15 Z308 15)⟩,⟨Z1318,(R Z4967 u76 76),Z1318,Z1318⟩,⟨Z2340,(R Z5674 u102 102),Z2340,Z2340⟩,⟨Z3113,Z6616,Z3113,Z3113⟩⟩,⟨⟨Z502,Z4361,(R Z7623 u44 44),Z502⟩,⟨Z1492,(R Z5056 u76 76),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z5815 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4648,Z7791,(R (R Z718 u70 70) u94 94)⟩,⟨(R u34 Z1822 34),(R Z5422 u102 102),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2765,(R (R Z6082 u44 44) u70 70),Z2765,Z2765⟩,⟨Z3455,(R Z6929 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z7109,(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z4856,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u34 Z2145 34),Z5564,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2995,(R Z6432 u44 44),Z2995,Z2995⟩⟩,⟨⟨Z353,Z4032,Z7396,Z353⟩,⟨Z1375,(R Z4988 u76 76),Z1375,Z1375⟩,⟨Z2357,(R Z5717 u102 102),Z2357,Z2357⟩,⟨(R u63 Z3140 63),(R (R Z6684 u44 44) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4440,(R Z7655 u44 44),(R u79 Z551 79)⟩,⟨(R Z1522 u22 22),Z5113,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2622 113),Z5882,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6830 u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4732,(R Z7836 u44 44),(R u79 Z746 79)⟩,⟨Z1886,(R Z5455 u102 102),Z1886,Z1886⟩,⟨(R u63 Z2824 63),Z6122,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3542,(R (R Z6969 u70 70) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3813,(R Z7143 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1236,(R Z4887 u106 106),Z1236,Z1236⟩,⟨Z2219,Z5600,Z2219,Z2219⟩,⟨(R u63 Z3030 63),(R Z6474 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4096 u76 76) u106 106),(R (R Z7443 u85 85) u94 94),(R u1 Z420 1)⟩,⟨Z1400,(R Z5009 u76 76),Z1400,Z1400⟩,⟨(R (R Z2399 u102 102) u106 106),Z5744,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3189,(R Z6718 u70 70),Z3189,Z3189⟩⟩,⟨⟨Z618,(R Z4520 u102 102),(R Z7683 u118 118),Z618⟩,⟨(R Z1631 u24 24),Z5138,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u20 Z2660 20),Z5984,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3323,(R Z6861 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z764 15),Z4753,(R Z7852 u118 118),(R u15 Z764 15)⟩,⟨Z1933,Z5485,Z1933,Z1933⟩,⟨(R Z2880 u40 40),(R Z6162 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3596,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3647,(R (R Z7034 u70 70) u118 118),(R u65 Z32 65)⟩,⟨(R u20 Z926 20),Z4813,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5521,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u49 Z2930 49),Z6290,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z258,Z3863,(R Z7172 u118 118),Z258⟩,⟨Z1291,(R Z4954 u76 76),Z1291,Z1291⟩,⟨Z2313,Z5652,Z2313,Z2313⟩,⟨(R Z3096 u44 44),(R Z6532 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z471,Z4184,(R Z7584 u94 94),Z471⟩,⟨(R Z1442 u84 84),(R (R Z5036 u76 76) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2528 113),(R Z5793 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3234 63),Z6747,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z682,(R Z4600 u102 102),(R (R (R Z7725 u44 44) u94 94) u118 118),Z682⟩,⟨Z1797,Z5166,Z1797,Z1797⟩,⟨(R u49 Z2706 49),(R Z6040 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3412,(R Z6893 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R Z7081 u85 85),(R u1 Z92 1)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z4837,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R Z2107 u33 33),(R Z5544 u106 106),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2975,(R Z6346 u85 85),Z2975,Z2975⟩⟩,⟨⟨(R u15 Z317 15),(R Z3976 u76 76),(R Z7350 u94 94),(R u15 Z317 15)⟩,⟨(R u82 Z1328 82),(R (R Z4972 u76 76) u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2344,(R Z5690 u106 106),Z2344,Z2344⟩,⟨Z3117,Z6628,Z3117,Z3117⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4376,(R Z7628 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5093 u102 102),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z5840 u106 106),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3259 127),(R Z6813 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4664 u106 106),(R Z7796 u118 118),(R (R Z722 u70 70) u94 94)⟩,⟨(R u104 Z1849 104),Z5429,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2776 u22 22),(R Z6090 u70 70),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3462,(R (R Z6934 u70 70) u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3761,Z7115,(R u20 Z147 20)⟩,⟨Z1174,(R Z4861 u106 106),Z1174,Z1174⟩,⟨Z2155,(R Z5571 u106 106),Z2155,Z2155⟩,⟨Z3009,(R Z6441 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4052 u76 76),(R Z7422 u85 85),(R (R Z376 u24 24) u40 40)⟩,⟨Z1387,(R Z4992 u76 76),Z1387,Z1387⟩,⟨(R u48 Z2361 48),(R Z5722 u102 102),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3154 127),Z6692,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4460,(R Z7662 u44 44),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5118 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z5938,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),(R Z6835 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4738 u76 76),(R Z7840 u118 118),(R u79 Z750 79)⟩,⟨Z1912,Z5459,Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R Z6128 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3559,(R Z6974 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3820,(R Z7150 u118 118),(R (R Z192 u76 76) u84 84)⟩,⟨Z1257,Z4902,Z1257,Z1257⟩,⟨Z2235,Z5607,Z2235,Z2235⟩,⟨(R u127 Z3049 127),Z6484,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4112 u76 76),(R Z7478 u85 85),(R u1 Z426 1)⟩,⟨Z1404,(R (R Z5014 u76 76) u106 106),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5751,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3196,(R Z6723 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z631 15),Z4532,(R Z7687 u118 118),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5142,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2666 20),Z5994,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3327,Z6871,Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4757,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u34 Z1943 34),(R Z5491 u106 106),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6234 u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3613,(R Z7010 u70 70),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R Z7015 u70 70),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4765,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5501,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u104 Z2902 104),Z6248,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R Z7161 u118 118),(R u1 Z200 1)⟩,⟨Z1265,(R Z4910 u76 76),Z1265,Z1265⟩,⟨Z2241,(R Z5622 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6500 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4140,(R (R Z7486 u85 85) u118 118),(R u65 Z446 65)⟩,⟨(R u20 Z1409 20),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z5759 u102 102),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3203,(R (R Z6729 u70 70) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z647 79),Z4552,(R Z7706 u94 94),(R u79 Z647 79)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5148 u102 102),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2684,(R Z6012 u44 44),Z2684,Z2684⟩,⟨Z3373,(R (R Z6876 u44 44) u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3661,Z7062,(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z964 u81 81) u84 84),Z4818,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5531,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u113 Z2947 113),(R Z6304 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3874,Z7320,(R Z270 u22 22)⟩,⟨Z1300,(R (R Z4959 u76 76) u106 106),Z1300,Z1300⟩,⟨Z2327,Z5661,Z2327,Z2327⟩,⟨Z3106,Z6590,Z3106,Z3106⟩⟩,⟨⟨Z480,Z4332,(R Z7603 u118 118),Z480⟩,⟨Z1452,(R Z5044 u76 76),Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R (R Z5799 u102 102) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),Z6775,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,(R Z4616 u102 102),(R (R Z7730 u94 94) u118 118),Z690⟩,⟨Z1812,(R Z5176 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2738 113),(R Z6054 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3432,(R Z6900 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7101,(R u65 Z116 65)⟩,⟨(R Z1048 u22 22),Z4848,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2131 u106 106),(R Z5553 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2984,(R Z6408 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z335 79),Z4004,(R Z7386 u118 118),(R u79 Z335 79)⟩,⟨Z1341,(R Z4978 u76 76),Z1341,Z1341⟩,⟨(R u48 Z2350 48),Z5706,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3122,Z6664,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z517 15),Z4404,(R Z7635 u94 94),(R u15 Z517 15)⟩,⟨Z1507,Z5102,Z1507,Z1507⟩,⟨(R u49 Z2597 49),(R Z5850 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),Z6821,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4688,(R Z7811 u44 44),(R u15 Z732 15)⟩,⟨(R u104 Z1861 104),Z5441,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2808 63),(R Z6100 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3510,(R Z6959 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3767,(R (R Z7123 u44 44) u94 94),(R u20 Z158 20)⟩,⟨(R u88 Z1218 88),(R Z4870 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2205,Z5587,Z2205,Z2205⟩,⟨(R Z3016 u106 106),(R Z6452 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4073 u76 76),(R Z7431 u85 85),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1393,(R Z5001 u76 76),Z1393,Z1393⟩,⟨Z2367,Z5730,Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R Z6704 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,(R Z4488 u106 106),Z7675,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5127,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z5960,Z2647,Z2647⟩,⟨(R Z3316 u112 112),(R Z6851 u44 44),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4743 u76 76),(R Z7845 u44 44),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),(R Z5466 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6148,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3575,(R (R Z6980 u70 70) u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R (R Z7027 u44 44) u70 70),(R u65 Z21 65)⟩,⟨(R u86 (R u82 Z908 82) 86),Z4803,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 Z2009 104),Z5509,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,Z6264,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R (R Z7165 u44 44) u118 118),(R u1 Z213 1)⟩,⟨(R Z1282 u81 81),(R (R Z4914 u76 76) u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5635 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3073,(R (R Z6516 u44 44) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),Z4152,Z7572,(R u65 Z452 65)⟩,⟨Z1413,(R (R Z5027 u76 76) u102 102),Z1413,Z1413⟩,⟨(R u49 Z2517 49),(R Z5771 u106 106),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6737 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4580,(R Z7711 u94 94),(R u79 Z658 79)⟩,⟨Z1770,(R Z5157 u102 102),Z1770,Z1770⟩,⟨(R Z2695 u84 84),(R Z6022 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3380,(R Z6881 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R Z7069 u85 85),(R u65 Z63 65)⟩,⟨(R Z969 u81 81),Z4825,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2089,(R Z5535 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2956 113),(R Z6320 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z3880,(R Z7332 u94 94),Z300⟩,⟨(R Z1309 u18 18),(R Z4964 u76 76),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2331,Z5671,Z2331,Z2331⟩,⟨Z3110,Z6600,Z3110,Z3110⟩⟩,⟨⟨Z484,Z4348,(R Z7618 u44 44),Z484⟩,⟨Z1470,(R Z5050 u76 76),Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R Z5804 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),(R Z6781 u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,Z4632,(R Z7788 u44 44),Z695⟩,⟨Z1817,Z5191,Z1817,Z1817⟩,⟨Z2756,(R Z6068 u70 70),Z2756,Z2756⟩,⟨Z3451,(R Z6924 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R Z7105 u118 118),(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),(R Z4852 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u34 Z2141 34),(R Z5558 u102 102),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2990,Z6426,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z344 79),(R Z4016 u102 102),(R (R Z7390 u44 44) u118 118),(R u79 Z344 79)⟩,⟨Z1369,(R (R Z4982 u76 76) u102 102),Z1369,Z1369⟩,⟨Z2354,Z5714,Z2354,Z2354⟩,⟨(R u63 Z3127 63),(R Z6676 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4428,(R Z7640 u94 94),(R u15 Z525 15)⟩,⟨Z1516,(R Z5106 u102 102),Z1516,Z1516⟩,⟨(R u49 Z2608 49),Z5861,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3269 63),Z6826,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4708,(R Z7817 u118 118),(R u79 Z743 79)⟩,⟨Z1871,(R Z5447 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z6112 u85 85),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3525,(R (R Z6966 u44 44) u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z163,Z3774,(R Z7127 u94 94),Z163⟩,⟨(R u88 Z1228 88),Z4880,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5597,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3023 63),Z6470,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4084 u76 76),(R (R (R Z7439 u44 44) u85 85) u94 94),(R u1 Z411 1)⟩,⟨Z1397,(R (R Z5005 u76 76) u106 106),Z1397,Z1397⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z5735 u106 106),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3184,(R Z6713 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R Z589 u44 44),Z4512,(R Z7679 u44 44),(R Z589 u44 44)⟩,⟨(R Z1628 u24 24),Z5135,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u20 Z2656 20),Z5978,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3320,Z6857,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),(R Z4748 u76 76),(R Z7849 u118 118),(R u15 Z761 15)⟩,⟨(R u34 Z1930 34),(R Z5479 u102 102),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2859,Z6156,Z2859,Z2859⟩,⟨Z3591,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7031 u70 70),(R u65 Z27 65)⟩,⟨Z917,Z4810,Z917,Z917⟩,⟨(R u104 Z2063 104),Z5518,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2921 49),Z6282,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z249,Z3858,Z7169,Z249⟩,⟨(R Z1287 u81 81),(R Z4920 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2300,Z5641,Z2300,Z2300⟩,⟨Z3093,(R (R Z6525 u94 94) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z462,Z4168,Z7577,Z462⟩,⟨Z1427,(R Z5033 u76 76),Z1427,Z1427⟩,⟨(R u113 Z2525 113),Z5787,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6744,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z671,(R (R Z4593 u102 102) u106 106),(R Z7722 u94 94),Z671⟩,⟨(R Z1788 u33 33),(R Z5163 u102 102),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2699 u84 84),(R Z6030 u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3395,(R Z6888 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R (R Z7077 u44 44) u85 85),(R u1 Z89 1)⟩,⟨(R u20 Z990 20),(R Z4831 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2099,Z5540,Z2099,Z2099⟩,⟨Z2966,(R Z6336 u85 85),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),Z3885,Z7342,(R u15 Z309 15)⟩,⟨(R u82 Z1322 82),(R Z4968 u76 76),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2341,(R Z5677 u102 102),Z2341,Z2341⟩,⟨Z3114,Z6618,Z3114,Z3114⟩⟩,⟨⟨(R Z506 u76 76),Z4364,(R Z7624 u44 44),(R Z506 u76 76)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5088,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z5816 u102 102),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3256 127),(R Z6792 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4652 u106 106),(R Z7792 u118 118),(R Z719 u70 70)⟩,⟨Z1828,Z5423,Z1828,Z1828⟩,⟨Z2767,(R (R Z6084 u44 44) u70 70),Z2767,Z2767⟩,⟨Z3456,(R (R Z6930 u70 70) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z7112,Z139⟩,⟨(R u88 Z1161 88),Z4857,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2146,(R Z5567 u106 106),Z2146,Z2146⟩,⟨Z2998,Z6436,Z2998,Z2998⟩⟩,⟨⟨Z354,Z4037,(R (R Z7412 u85 85) u94 94),Z354⟩,⟨Z1376,(R Z4989 u76 76),Z1376,Z1376⟩,⟨Z2358,(R (R Z5718 u102 102) u106 106),Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R Z6686 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4444 u106 106),Z7657,(R u79 Z555 79)⟩,⟨(R Z1525 u22 22),Z5114,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2623 113),Z5890,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),(R Z6831 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4733 u76 76),Z7837,(R u79 Z747 79)⟩,⟨(R Z1894 u33 33),Z5456,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u63 Z2826 63),Z6124,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3543,(R Z6970 u70 70),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3814,Z7144,(R Z189 u76 76)⟩,⟨Z1242,(R Z4888 u106 106),Z1242,Z1242⟩,⟨Z2223,(R Z5601 u106 106),Z2223,Z2223⟩,⟨(R u63 Z3036 63),(R Z6476 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4100 u76 76),(R Z7460 u85 85),(R u1 Z421 1)⟩,⟨Z1401,(R Z5010 u76 76),Z1401,Z1401⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z5745,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3190,(R Z6719 u70 70),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z621 15),Z4524,Z7684,(R u15 Z621 15)⟩,⟨(R u88 Z1649 88),(R Z5139 u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u20 Z2662 20),(R Z5985 u94 94),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3324,Z6862,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4754,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1934,Z5486,Z1934,Z1934⟩,⟨(R Z2881 u24 24),(R Z6164 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3598,(R (R Z6991 u70 70) u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3649,(R Z7035 u70 70),(R (R u65 Z34 65) u81 81)⟩,⟨Z936,Z4814,Z936,Z936⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5522,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u49 Z2932 49),Z6292,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z260,Z3864,(R Z7295 u85 85),Z260⟩,⟨Z1292,(R Z4955 u76 76),Z1292,Z1292⟩,⟨(R Z2316 u47 47),Z5653,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3097 u44 44),Z6572,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z472,Z4188,(R Z7585 u94 94),Z472⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5037 u76 76) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),(R Z5794 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3237 63),Z6767,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z683,(R Z4601 u102 102),(R (R Z7726 u44 44) u94 94),Z683⟩,⟨Z1799,Z5171,Z1799,Z1799⟩,⟨(R u49 Z2707 49),(R (R Z6042 u70 70) u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3415,(R Z6895 u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7095,(R u1 Z100 1)⟩,⟨Z1038,Z4838,Z1038,Z1038⟩,⟨(R Z2108 u33 33),Z5548,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2977,(R Z6348 u85 85),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z318 15),Z3980,(R (R Z7351 u94 94) u118 118),(R u15 Z318 15)⟩,⟨(R u82 Z1329 82),(R Z4973 u76 76),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2345,(R Z5691 u106 106),Z2345,Z2345⟩,⟨Z3118,(R Z6654 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R Z510 u106 106),Z4377,(R Z7630 u118 118),(R Z510 u106 106)⟩,⟨Z1501,(R Z5095 u106 106),Z1501,Z1501⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5841 u106 106),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3260 127),(R Z6816 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4668 u106 106),Z7804,(R (R Z723 u70 70) u94 94)⟩,⟨(R u104 Z1850 104),Z5430,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2777 u22 22),(R Z6092 u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3463,(R (R (R Z6935 u70 70) u85 85) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3762,(R Z7116 u118 118),(R u20 Z149 20)⟩,⟨(R Z1181 u85 85),Z4865,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u34 Z2156 34),Z5579,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3012 u106 106),(R Z6444 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4061 u76 76),(R (R Z7423 u85 85) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1388,(R (R Z4993 u76 76) u102 102),Z1388,Z1388⟩,⟨(R u48 Z2362 48),(R Z5723 u102 102),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3162 127),(R Z6696 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z567,Z4468,Z7663,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5120 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z5942,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3294 127),(R Z6836 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4739 u76 76),Z7841,(R u79 Z751 79)⟩,⟨Z1913,Z5461,Z1913,Z1913⟩,⟨(R u127 Z2840 127),Z6136,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3560,(R Z6976 u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3823,Z7151,(R (R Z193 u76 76) u84 84)⟩,⟨Z1259,(R Z4906 u76 76),Z1259,Z1259⟩,⟨Z2236,(R Z5608 u102 102),Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R Z6486 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4116 u76 76),(R (R Z7480 u44 44) u85 85),(R u65 Z434 65)⟩,⟨(R u20 Z1405 20),(R Z5018 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z5752,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3197,(R Z6725 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z633 15),Z4536,(R (R Z7700 u44 44) u94 94),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5143,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2667 20),Z5996,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3335,(R Z6872 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z786 79),Z4758,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,(R Z5492 u106 106),Z1944,Z1944⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6236 u85 85),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3614,(R (R Z7011 u44 44) u70 70),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36768 ok36768)
