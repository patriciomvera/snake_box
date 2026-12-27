import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s38209 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 990866690986311688) (lf 90117)) (node (lf 1269911) (lf 117658683621420) (lf 846766895268331556) (lf 1269911)) (node (lf 1630403) (lf 9150666010240467468316) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 882810539452432392) (lf 1990851) (lf 1990851))) (node (node (lf 9740061023700435124228) (lf 3359035) (lf 8560136001704948105224) (lf 9740061023700435124228)) (node (lf 819750800901554310) (lf 123158725419104) (lf 882806693443436586) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 1008923970718318632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355992209000575352874) (lf 1004410478975811604) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 3422724115) (lf 3342691) (lf 103366441533452) (lf 3422724115)) (node (lf 133603213615283) (lf 963882480107700240) (lf 990907379091210322) (lf 133603213615283)) (node (lf 14832672917) (lf 981896880630480942) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 860290894329774122) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 109964250251288) (lf 990893083024130068) (lf 84122774184073)) (node (lf 101717107974297) (lf 85766202261532) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555816989) (lf 1117015860944044096) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056379) (lf 891820484734795844) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597575) (lf 3326229) (lf 6272631650169745866760) (lf 1597575)) (node (lf 6509830169) (lf 109964250480692) (lf 1098968476817162276) (lf 6509830169)) (node (lf 1630279) (lf 95661806960680) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 105013292728332) (lf 1876165) (lf 1876165))) (node (node (lf 2885787659) (lf 3293509) (lf 9003056017858387312648) (lf 2885787659)) (node (lf 32438747488267) (lf 1008919577168183374) (lf 8560235099588448108586) (lf 32438747488267)) (node (lf 61028197523471) (lf 109963242799148) (lf 61028197523471) (lf 61028197523471)) (node (lf 1876173) (lf 765702102982148132) (lf 1876173) (lf 1876173))) (node (node (lf 15944596496403) (lf 3277173) (lf 990899676335603724) (lf 15944596496403)) (node (lf 33538661720085) (lf 83567179005976) (lf 8560235109484052758588) (lf 33538661720085)) (node (lf 118211661586583) (lf 963882482523619380) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 1004406082942500914) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537361555) (lf 878300893853155356) (lf 8560199058696801173524) (lf 10537361555)) (node (lf 103916399648939) (lf 963856087935975452) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 1117010368754810966) (lf 15101305037) (lf 15101305037)) (node (lf 1810621) (lf 1098986069003329604) (lf 1810621) (lf 1810621)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 7748380183268449107976) (lf 4630683653)) (node (lf 1351843) (lf 981891933365026870) (lf 9002812839971183280166) (lf 1351843)) (node (lf 8486466157489772093634) (lf 109963645501480) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 107764957872140) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997286160605194) (lf 3539279) (lf 846766893925957644) (lf 9887652997286160605194)) (node (lf 1351112876580225036) (lf 684626312492679184) (lf 8560172053591711318066) (lf 1351112876580225036)) (node (lf 1513271053890756686) (lf 927843783054671916) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040911023) (lf 1004418176631062564) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876933) (lf 3441023) (lf 7231862348601457147924) (lf 10268876933)) (node (lf 134702859493557) (lf 6862999526919656341528) (lf 9003056058540317540434) (lf 134702859493557)) (node (lf 2040009) (lf 963882482657837110) (lf 2040009) (lf 2040009)) (node (lf 16577781975) (lf 107764958822468) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129505521685) (lf 1080971123422527516) (lf 7748380198661611896868) (lf 51129505521685)) (node (lf 35738222026797) (lf 837755296893321244) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 1117012568046501978) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 1044946171204460618) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3326251) (lf 8117369107938839773192) (lf 4765048839)) (node (lf 1026919682161262724) (lf 113260637044800) (lf 8117450189224807006246) (lf 1026919682161262724)) (node (lf 1663051) (lf 119860189937704) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028456) (lf 127558314950668) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11745222791) (lf 3539287) (lf 101166478606348) (lf 11745222791)) (node (lf 1966254) (lf 112159850070032) (lf 891820490707484740) (lf 1966254)) (node (lf 1810643) (lf 136352864600108) (lf 1810643) (lf 1810643)) (node (lf 1990771) (lf 882810541465698342) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 109960826740752) (lf 6936741465019331723284) (lf 12282175639)) (node (lf 11437512784544503480342) (lf 1008916277895102488) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357895706) (lf 1117004870257147962) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 882810542942093372) (lf 17249018101) (lf 17249018101))) (node (node (lf 990895282853224596) (lf 123156241842216) (lf 7748434241857140441124) (lf 990895282853224596)) (node (lf 516155) (lf 981894680399265820) (lf 516155) (lf 516155)) (node (lf 843811) (lf 122609640030271) (lf 843811) (lf 843811)) (node (lf 8657838145) (lf 1098993765584724050) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 6124985639985762959368) (lf 155655)) (node (lf 1237135) (lf 131952334995500) (lf 9002857874867945439268) (lf 1237135)) (node (lf 178127595151426) (lf 102258474057768) (lf 178127595151426) (lf 178127595151426)) (node (lf 1876069) (lf 1004413776705437704) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499207) (lf 3350935) (lf 9002893888271801679880) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 136352865214584) (lf 945857088226738218) (lf 8486322024707295297670)) (node (lf 13758980293) (lf 1080987063388209192) (lf 13758980293) (lf 13758980293)) (node (lf 1925291) (lf 81370236452884) (lf 1925291) (lf 1925291))) (node (node (lf 5570453523) (lf 3309929) (lf 12348686348) (lf 5570453523)) (node (lf 6863008549520194945170) (lf 1117004867438575632) (lf 1099005864776204392) (lf 6863008549520194945170)) (node (lf 65426781003847) (lf 918836590645035060) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724918087124272316468) (lf 882798991828877354) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88520954912905) (lf 963859940656201752) (lf 7305757411287486660628) (lf 88520954912905)) (node (lf 101717040857240) (lf 963856087935942684) (lf 101717040857240) (lf 101717040857240)) (node (lf 191321466445852) (lf 119860459274330) (lf 191321466445852) (lf 191321466445852)) (node (lf 16846250171) (lf 1004413780731969604) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3473689) (lf 7231862342004387381256) (lf 1335443)) (node (lf 10805813401) (lf 981891933230809140) (lf 8560280132286187012132) (lf 10805813401)) (node (lf 12027736550504854511682) (lf 837768490630152232) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 122606552645644) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3227975) (lf 801722100888010764) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 1008923975214694486) (lf 846777896961278002) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 981883680853491756) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211047) (lf 122607895871524) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182728842672787832836) (lf 3375481) (lf 120952453726220) (lf 10182728842672787832836)) (node (lf 11363716799950764785700) (lf 981868287690604568) (lf 8117459212916736180292) (lf 11363716799950764785700)) (node (lf 1761481) (lf 1117004869854494772) (lf 1761481) (lf 1761481)) (node (lf 2023543) (lf 1004413779524010034) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 89620667170844) (lf 1098959680724140052) (lf 12550627475)) (node (lf 138001394393259) (lf 1116978477548273692) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832738461) (lf 1080987069293920352) (lf 14832738461) (lf 14832738461)) (node (lf 1056879) (lf 1004418178912763974) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 828755799051681800) (lf 13221568645)) (node (lf 1351717) (lf 102265520652346) (lf 909828290939273254) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1008908577555300392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 122608834625548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 3260753) (lf 90165322481676) (lf 3154255887)) (node (lf 61026049810471) (lf 702640709660016656) (lf 1098976173398556722) (lf 61026049810471)) (node (lf 1728595) (lf 13422297132) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 1044957720103157796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147990677) (lf 107212047671312) (lf 8117306064141126238228) (lf 12147990677)) (node (lf 103915996881045) (lf 8043591147639215128600) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101141145) (lf 109963645550650) (lf 15101141145) (lf 15101141145)) (node (lf 2039929) (lf 111063493705802) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 4496654376) (lf 6936741473815424745508) (lf 51131384569877)) (node (lf 33539064438813) (lf 8264979100320919928860) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695200) (lf 8043744299713359953998) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 115455096930384) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 882806691161735176) (lf 13355786375)) (node (lf 25841275035655) (lf 123156241842240) (lf 8560199068592405823526) (lf 25841275035655)) (node (lf 12175328519692063694914) (lf 113263388508200) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803301) (lf 1004392886789505044) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9346855575561) (lf 3277149) (lf 945849385739436044) (lf 9346855575561)) (node (lf 1466419) (lf 918834389205827600) (lf 1044942878038360132) (lf 1466419)) (node (lf 14832787653) (lf 123158993305644) (lf 14832787653) (lf 14832787653)) (node (lf 8255332435) (lf 122606687223846) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429642887) (lf 981891930814890000) (lf 9002776801278559600660) (lf 14429642887)) (node (lf 101717107859607) (lf 963882480644571160) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 117661166649408) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712114361) (lf 1004411581171810364) (lf 16712114361) (lf 16712114361))) (node (node (lf 516129) (lf 98959536521251) (lf 846777896021753892) (lf 516129)) (node (lf 1564855) (lf 927853683893977116) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 134155384815679) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 1099000919389798492) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 6936642379230459625480) (lf 1106053)) (node (lf 8191210140627507527822) (lf 109964250431534) (lf 8117450188125295378468) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 113254932512808) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564549) (lf 1004423672310235144) (lf 7852564549) (lf 7852564549))) (node (node (lf 684626317392527492) (lf 3473729) (lf 7748542312855034740744) (lf 684626317392527492)) (node (lf 57727112224777) (lf 123158993854560) (lf 846770193803214890) (lf 57727112224777)) (node (lf 1695823) (lf 819750793317302316) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 1004423673115541524) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161191059) (lf 3375473) (lf 134152767569932) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 6641530511643681980440) (lf 8117450201319434911804) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 1116991671687970868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114419) (lf 122606955659306) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805780617) (lf 1008913529116033048) (lf 8117414150532183326740) (lf 10805780617)) (node (lf 136351858475160) (lf 1116978477548240924) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810651) (lf 963883583377424462) (lf 1810651) (lf 1810651)) (node (lf 2056381) (lf 945863680263340100) (lf 2056381) (lf 2056381)))) (node (node (node (lf 872488965) (lf 3391773) (lf 7748371176069194350600) (lf 872488965)) (node (lf 15100813465) (lf 1080971125033140276) (lf 828755801064947750) (lf 15100813465)) (node (lf 118211393167559) (lf 927840484519739432) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927751) (lf 93464864047116) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 3162443) (lf 81369229328396) (lf 13624500363)) (node (lf 1053937981793255562) (lf 1080983768276009050) (lf 101167015788594) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 837769590141796396) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 1004410480049553444) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931263069331460) (lf 3506553) (lf 1098993765584617484) (lf 10182836931263069331460)) (node (lf 101716973740181) (lf 837753097467297816) (lf 9003056050843736145988) (lf 101716973740181)) (node (lf 16711950551) (lf 9150566944242804670516) (lf 16711950551) (lf 16711950551)) (node (lf 7986896983) (lf 1044932977064927282) (lf 7986896983) (lf 7986896983))) (node (node (lf 14698373275) (lf 112163273539612) (lf 9003056024455457079316) (lf 14698373275)) (node (lf 138001260044443) (lf 900818891990007836) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 981897982155374670) (lf 794719) (lf 794719)) (node (lf 909407) (lf 1098987168514957382) (lf 909407) (lf 909407)))) (node (node (node (lf 882795696851320965) (lf 3309863) (lf 7748398197666958622728) (lf 882795696851320965)) (node (lf 55528894308389) (lf 963872585778118714) (lf 1098979475289178150) (lf 55528894308389)) (node (lf 15638012103) (lf 113254932676648) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 14965932044) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301723143) (lf 3195219) (lf 1098968476816801804) (lf 5301723143)) (node (lf 11745452175) (lf 79167790317584) (lf 882808893406216252) (lf 11745452175)) (node (lf 12470404365078690807826) (lf 131948912050220) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13577380161132323209296) (lf 1004396186532397094) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3691192343) (lf 119859854393379) (lf 6567788569145960087572) (lf 3691192343)) (node (lf 6936804533563976614036) (lf 900819991233216536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133398278219) (lf 1008908577555349562) (lf 51133398278219) (lf 51133398278219)) (node (lf 1693419988264583272) (lf 115461540216914) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85837127663781805736280076) (lf 13086752808) (lf 8117333094534983532580) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 112160655540252) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101304993) (lf 9150593984532266614870) (lf 15101304993) (lf 15101304993)) (node (lf 1827007) (lf 127550328922192) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13355901063) (lf 3195187) (lf 990893082218823688) (lf 13355901063)) (node (lf 30239724199943) (lf 136350381572160) (lf 9003001991155533185062) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 131955086458920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461640) (lf 1004396185324437524) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389081661512728588) (lf 3440993) (lf 101167015542796) (lf 10035389081661512728588)) (node (lf 63225878454323) (lf 1008885487811166224) (lf 1044943977549987910) (lf 63225878454323)) (node (lf 16443400341) (lf 1008923970718318636) (lf 16443400341) (lf 16443400341)) (node (lf 16443662547) (lf 1004423674323501094) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 89620398571544) (lf 801722102901522452) (lf 13745439023113)) (node (lf 135801968418983) (lf 1117004867975446552) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 113263388508224) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712016057) (lf 122608163618876) (lf 16712016057) (lf 16712016057))) (node (node (lf 516111) (lf 100060054863916) (lf 101166076264484) (lf 516111)) (node (lf 11806492703664705601568) (lf 1080976071224852508) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 1004384089891045384) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 738665108095467528) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 7748299118475156291592) (lf 1597573)) (node (lf 4362346525) (lf 1008913530592428078) (lf 9002902910864219226148) (lf 4362346525)) (node (lf 15369609413) (lf 136347495268392) (lf 15369609413) (lf 15369609413)) (node (lf 16443580645) (lf 1098953083654234120) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803498022609030) (lf 3178821) (lf 8560235080896750436360) (lf 900803498022609030)) (node (lf 1400875) (lf 963883580894396494) (lf 9002857878166480322602) (lf 1400875)) (node (lf 44535523106831) (lf 1008901980485435436) (lf 44535523106831) (lf 44535523106831)) (node (lf 1925325) (lf 1098959680724262932) (lf 1925325) (lf 1925325))) (node (node (lf 14161240211) (lf 3506545) (lf 990895278289027084) (lf 14161240211)) (node (lf 64325524299827) (lf 8043483061248158040088) (lf 990895278289190972) (lf 64325524299827)) (node (lf 14430134423) (lf 1008916279774150708) (lf 14430134423) (lf 14430134423)) (node (lf 16712114405) (lf 1044957720505810986) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 1116999920173121560) (lf 8117450179329202356244) (lf 1269787)) (node (lf 67623924949035) (lf 85766202294300) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 1117005970708299854) (lf 14832853149) (lf 14832853149)) (node (lf 2105533) (lf 1044942878508122180) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 828753600028393480) (lf 1409392645)) (node (lf 303139) (lf 100066497396790) (lf 8560054953404329705510) (lf 303139)) (node (lf 127007083520135) (lf 1116991671687872552) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 12819300364) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 3293515) (lf 1098959680723648524) (lf 24740957921293)) (node (lf 24741897609229) (lf 1117015863829921888) (lf 1098979476094484530) (lf 24741897609229)) (node (lf 62128917192783) (lf 1008906378532012076) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 1004413778584485924) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 3416479) (lf 6125057704176870785044) (lf 12147925139)) (node (lf 99517816152213) (lf 927825091356885016) (lf 1044950569250865232) (lf 99517816152213)) (node (lf 16711868569) (lf 927851486615552054) (lf 16711868569) (lf 16711868569)) (node (lf 16712130775) (lf 1098976173398679602) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 981891931620196380) (lf 6936723459416915230756) (lf 33537051025429)) (node (lf 9224227824150619963546) (lf 8043591149838238384156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 981902380201885782) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 945866978798223434) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 828760197098258440) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 1080966176089964602) (lf 8560136018197622521894) (lf 88255274414894044026257412)) (node (lf 13490495625) (lf 131948912050216) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860044900) (lf 120952655151116) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745239183) (lf 3342675) (lf 846767993437601804) (lf 11745239183)) (node (lf 131403384971407) (lf 927820693310341136) (lf 945859288189517884) (lf 131403384971407)) (node (lf 16309215443) (lf 117661166649388) (lf 16309215443) (lf 16309215443)) (node (lf 17248952553) (lf 105015709843494) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838659591) (lf 89619861700624) (lf 7305658332095684329492) (lf 5838659591)) (node (lf 9002857884217955877012) (lf 1008889885857677336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133398212635) (lf 1080973874214862906) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775554745) (lf 127556168122472) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990879889489084564) (lf 113260637044776) (lf 6936777502612443775012) (lf 990879889489084564)) (node (lf 12685107357) (lf 1080949679992602652) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 122608700391487) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 990907373118521426) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13745036271623) (lf 3359031) (lf 7453331357280361742344) (lf 13745036271623)) (node (lf 88859811120685952352403462) (lf 113263121031246) (lf 8117369126630537445418) (lf 88859811120685952352403462)) (node (lf 120410282221707) (lf 1008919572671741992) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 122607895740436) (lf 1925227) (lf 1925227))) (node (node (lf 87970662170760) (lf 3539297) (lf 945853783786012684) (lf 87970662170760)) (node (lf 92487031319406406267060242) (lf 981894679593959440) (lf 115461069619280) (lf 92487031319406406267060242)) (node (lf 2007237) (lf 900818893197967406) (lf 2007237) (lf 2007237)) (node (lf 16846315731) (lf 1099000915765919782) (lf 16846315731) (lf 16846315731))) (node (node (lf 1261025489527685140) (lf 878301993096364056) (lf 882806691967041556) (lf 1261025489527685140)) (node (lf 9076653869361651925158) (lf 9150593950447406153752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 136353133035584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 1044938474623066172) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 13423370284) (lf 1098979475154960420) (lf 1319063)) (node (lf 581699) (lf 8265069172313467502620) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1004400582565707784) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 101164196659208) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1044909887320064008) (lf 155653)) (node (lf 1269903) (lf 119857706909740) (lf 7748479277853414228004) (lf 1269903)) (node (lf 1663171) (lf 95660598984744) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 882780300131205128) (lf 1990819) (lf 1990819))) (node (node (lf 9740061028098481635332) (lf 3391803) (lf 9002857859474782650376) (lf 9740061028098481635332)) (node (lf 1035927981531652258) (lf 123158725681248) (lf 891813892698193962) (lf 1035927981531652258)) (node (lf 8634004080183119200394) (lf 1080981565829988392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958123) (lf 1004411578487455764) (lf 1958123) (lf 1958123))) (node (node (lf 5570207763) (lf 3178857) (lf 107764488110092) (lf 5570207763)) (node (lf 102816619585683) (lf 981896878617214992) (lf 1044950574619754578) (lf 102816619585683)) (node (lf 16443285653) (lf 1008918478394753070) (lf 16443285653) (lf 16443285653)) (node (lf 1675405039932162148) (lf 846770194809847850) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10268893333) (lf 112161126023192) (lf 1044936278552674324) (lf 10268893333)) (node (lf 136901614297269) (lf 109961632088092) (lf 136901614297269) (lf 136901614297269)) (node (lf 191321466445914) (lf 1117024657037197376) (lf 191321466445914) (lf 191321466445914)) (node (lf 16846315739) (lf 1004411581708681284) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1204363) (lf 3375385) (lf 6567779555349635563528) (lf 1204363)) (node (lf 4362346513) (lf 112163273736244) (lf 8117513238520078680100) (lf 4362346513)) (node (lf 56630687948871) (lf 109962840096808) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876133) (lf 122605478772748) (lf 1876133) (lf 1876133))) (node (node (lf 5033271307) (lf 3342661) (lf 738671705165299724) (lf 5033271307)) (node (lf 58827831894059) (lf 1008919579315667022) (lf 8560280135584721895466) (lf 58827831894059)) (node (lf 100949364644900102929465358) (lf 112162266054700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957100675276) (lf 1004396186398179364) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 29139004465171) (lf 3309941) (lf 1044942872669356044) (lf 29139004465171)) (node (lf 64325524299813) (lf 112160386908184) (lf 8560280145480326545468) (lf 64325524299813)) (node (lf 135804116066455) (lf 981896881033134132) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007269) (lf 882810542271004722) (lf 2007269) (lf 2007269))) (node (node (lf 10537361547) (lf 878301993364799516) (lf 9002920916466635718676) (lf 10537361547)) (node (lf 103916399648923) (lf 981870486713892892) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890863261) (lf 1008926176720978010) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153058959936684220) (lf 1099000917779185732) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 8117315064743311228936) (lf 4630814725)) (node (lf 1368227) (lf 1008913531129298998) (lf 846777896155971622) (lf 1368227)) (node (lf 7896134315035445444742) (lf 112162668757032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 107758515421196) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997285959254020) (lf 3178833) (lf 882795691481792524) (lf 9887652997285959254020)) (node (lf 1351112876580175884) (lf 918817896531165200) (lf 9002893911361545863218) (lf 1351112876580175884)) (node (lf 1513262256791076880) (lf 1008908577555300396) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040714415) (lf 1004423674189283364) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147957909) (lf 3473791) (lf 7305649324896429572116) (lf 12147957909)) (node (lf 101716973625493) (lf 810731500105793560) (lf 9003056064037875679324) (lf 101716973625493)) (node (lf 1646745) (lf 1008918478931623990) (lf 1646745) (lf 1646745)) (node (lf 16577781943) (lf 122608701341764) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129505521677) (lf 1116982328255512604) (lf 8117315080136474017828) (lf 51129505521677)) (node (lf 35738222026781) (lf 900822190524940316) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313297) (lf 1080987069562355808) (lf 70925010313297) (lf 70925010313297)) (node (lf 2056415) (lf 1044957722653294666) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 8560090965708674318344) (lf 9597689991)) (node (lf 1026919682161262724) (lf 113262784528448) (lf 8560172046994641551398) (lf 1026919682161262724)) (node (lf 58829979639883) (lf 123158724870184) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 134153237331980) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706439) (lf 3490139) (lf 846770192460890124) (lf 13892706439)) (node (lf 16107552912) (lf 900818891184701456) (lf 909834889216999492) (lf 16107552912)) (node (lf 1728709) (lf 113263388508204) (lf 1728709) (lf 1728709)) (node (lf 7852679251) (lf 1004410480183771174) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429659287) (lf 109964250185744) (lf 7231889370199221420052) (lf 14429659287)) (node (lf 101717107957927) (lf 1080973871933161496) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 8855446063959214129210) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956283577) (lf 882808887433527356) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270363) (lf 131952334995496) (lf 8117369123332002562084) (lf 270363)) (node (lf 516151) (lf 1008916278163537948) (lf 516151) (lf 516151)) (node (lf 942187) (lf 122610311200831) (lf 942187) (lf 942187)) (node (lf 2105593) (lf 1099000918718709842) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 155659) (lf 3326217) (lf 6272559592575707807752) (lf 155659)) (node (lf 1826967) (lf 136350381572140) (lf 7305793448880598712356) (lf 1826967)) (node (lf 178125514752004) (lf 4295327784) (lf 178125514752004) (lf 178125514752004)) (node (lf 7852597349) (lf 74773166686216) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3375425) (lf 7453376393276635529224) (lf 84122371432581)) (node (lf 22542605918217) (lf 113263389466702) (lf 1044936280029069354) (lf 22542605918217)) (node (lf 14832738507) (lf 1117015860944044072) (lf 14832738507) (lf 14832738507)) (node (lf 16040943819) (lf 122605479264276) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3342697) (lf 115461069619212) (lf 10134659219)) (node (lf 8929061901273753084066) (lf 8043708236831480463376) (lf 7305793462074738245692) (lf 8929061901273753084066)) (node (lf 47834326425623) (lf 9150422829054728552500) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675403390463279156) (lf 1004410480452206634) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 101715094446217) (lf 963877532842246168) (lf 7453331363877431509012) (lf 101715094446217)) (node (lf 136351858475188) (lf 981870486713860124) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305051) (lf 123158994157664) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 107758515519556) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3490073) (lf 7305649318299359805448) (lf 1597587)) (node (lf 10805813393) (lf 1008905283517022260) (lf 9003001990056021557284) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 98960341893160) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986815079) (lf 105014500835340) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3260743) (lf 101165002031116) (lf 13624270987)) (node (lf 102816082649227) (lf 1008923977362178134) (lf 882806693980307506) (lf 102816082649227)) (node (lf 113813078204559) (lf 1008905279020367916) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 1004406082002976804) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836931263069331474) (lf 3424633) (lf 127550328799244) (lf 10182836931263069331474)) (node (lf 11363716799950764670996) (lf 1008889885857480728) (lf 8560181070686570725444) (lf 11363716799950764670996)) (node (lf 2040023) (lf 8265069185507607035956) (lf 2040023) (lf 2040023)) (node (lf 8121147495) (lf 122607492530226) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 107212853215260) (lf 8117513229723985657876) (lf 14698111123)) (node (lf 102816351084699) (lf 918829991964557340) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810589) (lf 1117015866312949856) (lf 1810589) (lf 1810589)) (node (lf 1056863) (lf 990900776048754758) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 6936741458422261956616) (lf 11074183301)) (node (lf 29140078370853) (lf 109964250529850) (lf 101166210482214) (lf 29140078370853)) (node (lf 13490512069) (lf 1116994970222805032) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 111057050353676) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3293521) (lf 945846087204503564) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 900805697044971536) (lf 8117513246216660074546) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 13690732588) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084153425) (lf 1098968476817285156) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12147925125) (lf 10939293740) (lf 8560027921910960783380) (lf 12147925125)) (node (lf 134702859460773) (lf 8264952076524132401176) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711753881) (lf 112162668806202) (lf 16711753881) (lf 16711753881)) (node (lf 66528440393833) (lf 122609103994954) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51131384569869) (lf 100066497314856) (lf 7231889378995314442276) (lf 51131384569869)) (node (lf 35738221977645) (lf 8855274910680699322396) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471084095471648) (lf 8265105228598277226574) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 122609640030288) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 891813890416492552) (lf 11208351879)) (node (lf 56628003282983) (lf 123158389325888) (lf 1044926379995037734) (lf 56628003282983)) (node (lf 12175256455500754599946) (lf 117661435084840) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803273) (lf 860278798225293332) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 18143082815497) (lf 3342685) (lf 990885382684229644) (lf 18143082815497)) (node (lf 32439284441139) (lf 900822189719633936) (lf 1098986073566904388) (lf 32439284441139)) (node (lf 14832787605) (lf 131955086458924) (lf 14832787605) (lf 14832787605)) (node (lf 7718199347) (lf 945860936248999974) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 1116999919636250640) (lf 828760197903564820) (lf 14429905047)) (node (lf 135802102669479) (lf 981896879154085912) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 123158724870208) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018089) (lf 909830485197799484) (lf 17249018089) (lf 17249018089))) (node (node (lf 778273) (lf 98966985670700) (lf 882806693040783396) (lf 778273)) (node (lf 1564847) (lf 963882480913006620) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 134153237332063) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 1099005860212703327) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 7231790284410349322248) (lf 1138821)) (node (lf 1318945) (lf 112161864310830) (lf 8560172045895129923620) (lf 1318945)) (node (lf 13758963909) (lf 117653515894824) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 1044940126038065160) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 9002920909869565952008) (lf 7379382255801213173892)) (node (lf 1333088032240467976) (lf 123158994116704) (lf 7748479281151949111338) (lf 1333088032240467976)) (node (lf 44535523139655) (lf 837765192095219756) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 1044916484390510612) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3441009) (lf 882808885621522444) (lf 12013723795)) (node (lf 1482805) (lf 702645109048705048) (lf 8560172059089269456956) (lf 1482805)) (node (lf 12618104422856248573974) (lf 112163609280564) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007283) (lf 1004418177033715754) (lf 2007283) (lf 2007283))) (node (node (lf 12416458905) (lf 1080953530968047640) (lf 8560136008302017871892) (lf 12416458905)) (node (lf 136351858458776) (lf 783712100156801052) (lf 136351858458776) (lf 136351858458776)) (node (lf 14832853149) (lf 981897981886939214) (lf 14832853149) (lf 14832853149)) (node (lf 16846135485) (lf 1004418178778546244) (lf 16846135485) (lf 16846135485)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 8117306057544056471560) (lf 1409359877)) (node (lf 15100813457) (lf 1116991674574110772) (lf 6936741474914936373286) (lf 15100813457)) (node (lf 127007486189767) (lf 963869282075574312) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986798663) (lf 122606955347980) (lf 7986798663) (lf 7986798663))) (node (node (lf 909820593553129611) (lf 3195211) (lf 945837291111350284) (lf 909820593553129611)) (node (lf 1053944578863022218) (lf 1080983770423492698) (lf 945857088763609138) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 109963377033260) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 891802892548751396) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516071190675) (lf 3539321) (lf 1044956066809085964) (lf 99516071190675)) (node (lf 134702591025331) (lf 83567179038744) (lf 1044946171204337738) (lf 134702591025331)) (node (lf 15101255833) (lf 9150593965840568942644) (lf 15101255833) (lf 15101255833)) (node (lf 7986667575) (lf 1044957721042681906) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 927831143905607708) (lf 6272640672762163413028) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 918833290499489820) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 1008919579919646798) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 1099000917913403462) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3326247) (lf 8117333079141820743688) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 981886984287633466) (lf 7231970444888118886438) (lf 88253503491431971867082756)) (node (lf 13490512009) (lf 117653516058664) (lf 13490512009) (lf 13490512009)) (node (lf 62129454227497) (lf 115455096930316) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5301985295) (lf 3227987) (lf 765703198936973324) (lf 5301985295)) (node (lf 16040452267) (lf 810727101253877776) (lf 891816092660973628) (lf 16040452267)) (node (lf 12470512451469747699730) (lf 136347495432236) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194345) (lf 860285396503117862) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838675991) (lf 878285499884830736) (lf 828753600833699860) (lf 5838675991)) (node (lf 9002857885867424759972) (lf 900822190256504856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 67626206978131) (lf 1080966172667019322) (lf 67626206978131) (lf 67626206978131)) (node (lf 1693423836756623464) (lf 122609640865874) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 103914386186389) (lf 13423108136) (lf 8560054952304818077732) (lf 103914386186389)) (node (lf 11658630518499585720348) (lf 927827290380304412) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1153045214564941984) (lf 122605479125012) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 127558314950736) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13356032135) (lf 3227955) (lf 1044936277747367944) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 13691846819) (lf 9003056034351061729318) (lf 88859811120685952419553314)) (node (lf 120410416455883) (lf 136353133035560) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129425608) (lf 860285395295158292) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035389081661512728584) (lf 3473761) (lf 846774590507466764) (lf 10035389081661512728584)) (node (lf 32439284424723) (lf 112163608985616) (lf 1098987173078532166) (lf 32439284424723)) (node (lf 1810629) (lf 1080983764853276716) (lf 1810629) (lf 1810629)) (node (lf 16443662515) (lf 1044940128051331110) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143619751945) (lf 107212584615960) (lf 8560090972305744085012) (lf 18143619751945)) (node (lf 135801968418967) (lf 7896134288639582126104) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407790235) (lf 119860458373184) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 945859282216828988) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778255) (lf 102265520603180) (lf 945857087824085028) (lf 778255)) (node (lf 1441222253865320480) (lf 1117004868243882012) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925351) (lf 1004392885984198664) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 747672307484426248) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 8117233999950018412552) (lf 1138823)) (node (lf 6509830173) (lf 1080971124630487086) (lf 8117477209723059650596) (lf 6509830173)) (node (lf 13758931077) (lf 810743593928343592) (lf 13758931077) (lf 13758931077)) (node (lf 15638241477) (lf 1098983321566609416) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803498022609028) (lf 3195205) (lf 9002956938666584981512) (lf 900803498022609028)) (node (lf 32438747504683) (lf 963883583041880142) (lf 8560172049193664806954) (lf 32438747504683)) (node (lf 61028197556295) (lf 819754091852234796) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974501) (lf 1099000914557960212) (lf 1974501) (lf 1974501))) (node (node (lf 14161436819) (lf 3539313) (lf 1044938474622779404) (lf 14161436819)) (node (lf 29140480991253) (lf 8264843990133075312664) (lf 1044938474622943292) (lf 29140480991253)) (node (lf 16577650887) (lf 1080973873812209716) (lf 16577650887) (lf 16577650887)) (node (lf 2040053) (lf 1099000916034355242) (lf 2040053) (lf 2040053))) (node (node (lf 3959660571) (lf 89620666974236) (lf 8560172037099036901396) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 109961632120860) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305037) (lf 981902379933450326) (lf 15101305037) (lf 15101305037)) (node (lf 17248788669) (lf 1044942872669577284) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 6936723444023752441864) (lf 2483134469)) (node (lf 319523) (lf 109964250497078) (lf 9002776811174164250662) (lf 319523)) (node (lf 127008023109831) (lf 109963377033256) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 14966784012) (lf 15638257863) (lf 15638257863))) (node (node (lf 80999653353768227677749252) (lf 3342667) (lf 747687700647411724) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 1117015865977405536) (lf 7231970451485188653106) (lf 33538124898317)) (node (lf 53331750412305) (lf 102258876825644) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 90166329475108) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516339658901) (lf 3359103) (lf 6272631656766815633428) (lf 99516339658901)) (node (lf 134702322573477) (lf 981868287690637336) (lf 1044956066809086032) (lf 134702322573477)) (node (lf 1843401) (lf 963880283634581558) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 1099000916571226162) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237069845) (lf 1008895937198424092) (lf 7231871364596804927524) (lf 51129237069845)) (node (lf 9224227823600260169882) (lf 8264952078723155656732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 1008923977966157910) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 1004418179181199434) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 6936777487219280986120) (lf 4764803079)) (node (lf 98967120789636) (lf 13423370304) (lf 9002857875967457067046) (lf 98967120789636)) (node (lf 128106595131529) (lf 136347495432232) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 122610311200780) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892722831) (lf 3359063) (lf 882796790993436684) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 963849490866176016) (lf 990895284463304764) (lf 8781505959233624260750)) (node (lf 16309248211) (lf 119860189937708) (lf 16309248211) (lf 16309248211)) (node (lf 1974505) (lf 122607895887910) (lf 1974505) (lf 1974505))) (node (node (lf 5838921751) (lf 878300893047848976) (lf 8117315071340380995604) (lf 5838921751)) (node (lf 9002857885867424645268) (lf 112163609051160) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 50033349713947) (lf 1117002671233892410) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130793) (lf 127558315606120) (lf 16712130793) (lf 16712130793))) (node (node (lf 8117414157133615939732) (lf 117658683621416) (lf 7231925407792333471780) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 1116978477548437532) (lf 12685058205) (lf 12685058205)) (node (lf 876647) (lf 107764958093380) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 1004423677276291154) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 22541666164743) (lf 3424567) (lf 846751502105542664) (lf 22541666164743)) (node (lf 100617059360903) (lf 117661167542358) (lf 8560090984400371990570) (lf 100617059360903)) (node (lf 129207314800843) (lf 1080977167783411752) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960523) (lf 1004406080929234964) (lf 7449960523) (lf 7449960523))) (node (node (lf 1204243) (lf 3162467) (lf 990889780730806284) (lf 1204243)) (node (lf 102816619602099) (lf 1008916277358231568) (lf 120958627840080) (lf 102816619602099)) (node (lf 1613973) (lf 918833291707449390) (lf 1613973) (lf 1613973)) (node (lf 16846315699) (lf 1004400584847409194) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261021641035644936) (lf 837759151089598488) (lf 891813891221798932) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 85764860084252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1117005965339246656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056435) (lf 1044957721713770556) (lf 2056435) (lf 2056435))) (node (node (lf 1319055) (lf 13691543596) (lf 7231970443788607258660) (lf 1319055)) (node (lf 614467) (lf 9150512887853136592924) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 105015709597704) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 846751500762972168) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 1098953083653816328) (lf 286725)) (node (lf 1564827) (lf 123156241842220) (lf 8117414159328276348964) (lf 1564827)) (node (lf 1728707) (lf 98959536521256) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 1004410478170505224) (lf 1597603) (lf 1597603))) (node (node (lf 9740061028098951421956) (lf 3506491) (lf 7453367386077380771848) (lf 9740061028098951421956)) (node (lf 1035923583015338118) (lf 131954818441328) (lf 909828291207708714) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 1080983764853276712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056427) (lf 909808494965243924) (lf 2056427) (lf 2056427))) (node (node (lf 5570224147) (lf 3211625) (lf 108863999754252) (lf 5570224147)) (node (lf 133603213631667) (lf 1008918476381487120) (lf 1044956072177893468) (lf 133603213631667)) (node (lf 1098999269451923604) (lf 837768491032854580) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724918087124272316468) (lf 1004406082405629994) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10268893321) (lf 112163273506840) (lf 1098979474081218580) (lf 10268893321)) (node (lf 136901614297241) (lf 112160655343644) (lf 136901614297241) (lf 136901614297241)) (node (lf 1567305453124927516) (lf 113263389507662) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315707) (lf 909834889686761540) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3408153) (lf 828752500516749320) (lf 1335435)) (node (lf 6509830161) (lf 927840490224205876) (lf 8560235096289913225252) (lf 6509830161)) (node (lf 47834057990151) (lf 112161863352360) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 105014366601228) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3162439) (lf 747678904554258444) (lf 2885804043)) (node (lf 58827026554891) (lf 1117005968225271886) (lf 9003001993354556440618) (lf 58827026554891)) (node (lf 100949364644900102929432590) (lf 927840484519739436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1004400584444756004) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 3342709) (lf 1098986069003108364) (lf 15944596496389)) (node (lf 64325524299797) (lf 927825091356852248) (lf 9003002003250161090620) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 1008918478797406260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 1004410480989077554) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550643867) (lf 837759151358033948) (lf 990873288056635412) (lf 12550643867)) (node (lf 138001394393267) (lf 1008892084880769052) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 1080983770759037018) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 1004413780866187334) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 9002758780282980319240) (lf 10000343173)) (node (lf 1400995) (lf 1080971125167358006) (lf 882806693175001126) (lf 1400995)) (node (lf 8486430125394151096454) (lf 963872580610506792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 122608700391436) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997286160605188) (lf 3211601) (lf 891802890870751244) (lf 9887652997286160605188)) (node (lf 1433647) (lf 8264825971336519286800) (lf 9002902918560800620594) (lf 1433647)) (node (lf 1513271052884099088) (lf 1080966172666970156) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8855513644349823500462) (lf 1044940127917113380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339626117) (lf 3506559) (lf 738671708118220820) (lf 99516339626117)) (node (lf 134702591025317) (lf 918833290231054360) (lf 134702591025317) (lf 134702591025317)) (node (lf 2039961) (lf 1080976072969682998) (lf 2039961) (lf 2039961)) (node (lf 16577650871) (lf 108864470450246) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 1116999920441557020) (lf 9002758795676143108132) (lf 33537050976269)) (node (lf 33539064504365) (lf 918836589034422300) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 1117015866581385312) (lf 53332555735073) (lf 53332555735073)) (node (lf 2056383) (lf 1098989367538212938) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 9002812823478508863496) (lf 10134560903)) (node (lf 1368103) (lf 119857706909760) (lf 9002893904764476096550) (lf 1368103)) (node (lf 50033081278475) (lf 131954818023464) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789404873) (lf 134148203995148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892968591) (lf 3178845) (lf 882798990016725004) (lf 13892968591)) (node (lf 16107552912) (lf 918833289694183440) (lf 107764488208452) (lf 16107552912)) (node (lf 2007251) (lf 117661435084844) (lf 2007251) (lf 2007251)) (node (lf 7852679219) (lf 1004411579695415334) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 112161125957648) (lf 765693305882492948) (lf 12282159251)) (node (lf 101717107957911) (lf 1117002668952191000) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 13691846720) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114409) (lf 1004410481660166204) (lf 16712114409) (lf 16712114409))) (node (node (lf 270359) (lf 136350381572136) (lf 8560090981101837107236) (lf 270359)) (node (lf 516143) (lf 1080973872201596956) (lf 516143) (lf 516143)) (node (lf 876579) (lf 120959097626716) (lf 876579) (lf 876579)) (node (lf 2105585) (lf 1044957723861254236) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 6567707497755597504520) (lf 286739)) (node (lf 1564815) (lf 136352529055788) (lf 882795692287361060) (lf 1564815)) (node (lf 1459221259480481796) (lf 13422133288) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258181) (lf 1004418174752014344) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 3408193) (lf 8117459179931387346952) (lf 110510650499205)) (node (lf 57727112241189) (lf 117661435977814) (lf 1098979475557613610) (lf 57727112241189)) (node (lf 14832738501) (lf 1117024657037197352) (lf 14832738501) (lf 14832738501)) (node (lf 16040943787) (lf 945837291984273428) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3391851) (lf 120958627840012) (lf 10403094675)) (node (lf 8929043885775664726162) (lf 702645107438092312) (lf 7453367414664683094076) (lf 8929043885775664726162)) (node (lf 12618104422856248672326) (lf 109963242897460) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1675405039932047412) (lf 1004411579963850794) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 10268876937) (lf 981891931351760920) (lf 846758099175309332) (lf 10268876937)) (node (lf 1116994424628740248) (lf 1008892084880736284) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101305051) (lf 131955087179888) (lf 15101305051) (lf 15101305051)) (node (lf 2056437) (lf 122608700489796) (lf 2056437) (lf 2056437)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 7453223270889304653832) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 1008913530995081268) (lf 9003056033251550101540) (lf 15100813469)) (node (lf 12027736546106338197510) (lf 109963242799144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 122606686879756) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476885643) (lf 3293511) (lf 846758097832804364) (lf 11476885643)) (node (lf 837765199679471754) (lf 1080981571400237142) (lf 891813893235064882) (lf 837765199679471754)) (node (lf 131405532717199) (lf 1080962874132037676) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 882810541331480612) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 990907372917112844) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 1080947480969150488) (lf 1044942872669454404) (lf 103916265447603)) (node (lf 1761433) (lf 9150512901047276126260) (lf 1761433) (lf 1761433)) (node (lf 8121147479) (lf 1004418177570586674) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 109962102800412) (lf 8560235087493820203028) (lf 12550627467)) (node (lf 138001260109995) (lf 6862999529118679597084) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832738461) (lf 1117024662405972080) (lf 14832738461) (lf 14832738461)) (node (lf 974959) (lf 1004423676470984774) (lf 974959) (lf 974959)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 7231889363602151653384) (lf 13221666949)) (node (lf 55528357437477) (lf 112162669617210) (lf 990893084232089638) (lf 55528357437477)) (node (lf 128106595147973) (lf 13422297128) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454243881) (lf 122609103093772) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5301723147) (lf 3342673) (lf 990882084149297164) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 918820095554453520) (lf 9003001997752602951730) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 113254932676652) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200723048) (lf 1099000915631702052) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 6641530511650192507012) (lf 107214463729699) (lf 9002749779680795328532) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 8855247886883911794712) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867253129368) (lf 927843783054721082) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926621122665) (lf 12819300432) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85835946946058649289785356) (lf 102265520603176) (lf 765702101975515172) (lf 85835946946058649289785356)) (node (lf 35738221977629) (lf 9150422815860589019164) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450596896) (lf 8265123242996786741326) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1958111) (lf 120952655151184) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 909828288926007304) (lf 13355835527)) (node (lf 30239321546759) (lf 131952334995520) (lf 8117513239619590307878) (lf 30239321546759)) (node (lf 12175328513094792527882) (lf 119860458373160) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9150666052579048063176) (lf 1004393986301149204) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361882121) (lf 3318163) (lf 1044928579017981964) (lf 44531361882121)) (node (lf 30240126951443) (lf 109960826978320) (lf 108863999836230) (lf 30240126951443)) (node (lf 16443400389) (lf 136353133035564) (lf 16443400389) (lf 16443400389)) (node (lf 16577896691) (lf 1004418176765280294) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 878287699444989976) (lf 6936777493816350752788) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 1008918476918358040) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 131954818023488) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 1004413780195098684) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221199) (lf 98960543219756) (lf 891813892295540772) (lf 221199)) (node (lf 1441187619047702560) (lf 981896879422521372) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990885) (lf 122604673400840) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1099005867393450088) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 7305577260705321746440) (lf 1204357)) (node (lf 2214830105) (lf 963877534318641198) (lf 9002893903664964468772) (lf 2214830105)) (node (lf 15369576645) (lf 123151745122344) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 1044909887320743944) (lf 6778560549) (lf 6778560549))) (node (node (lf 900799099506311300) (lf 3522881) (lf 1044909887320621064) (lf 900799099506311300)) (node (lf 1333122667058085896) (lf 131955086876784) (lf 8117414162626811232298) (lf 1333122667058085896)) (node (lf 61028331806795) (lf 109962840096812) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974507) (lf 1044957719029415956) (lf 1974507) (lf 1974507))) (node (node (lf 14161207443) (lf 3457393) (lf 103359462211596) (lf 14161207443)) (node (lf 33538661834789) (lf 900805697581842456) (lf 909830484191166524) (lf 33538661834789)) (node (lf 14430134471) (lf 927851486481334324) (lf 14430134471) (lf 14430134471)) (node (lf 16443662517) (lf 1004423674591936554) (lf 16443662517) (lf 16443662517))) (node (node (lf 12416393353) (lf 1080971123154092056) (lf 9002857866071852417044) (lf 12416393353)) (node (lf 1531963) (lf 810733698323677212) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1008919579651211342) (lf 14832853197) (lf 14832853197)) (node (lf 2105589) (lf 990899676537126980) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 9002749773083725561864) (lf 2483101701)) (node (lf 1008894837687255184) (lf 1116999922052169780) (lf 7231889380094826070054) (lf 1008894837687255184)) (node (lf 113812943986823) (lf 1008905279020367912) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 105015306240012) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740152582155) (lf 3244363) (lf 990873288056143884) (lf 24740152582155)) (node (lf 8633913991695749628042) (lf 1080987066810892384) (lf 990893085037396018) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 112162400288812) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194343) (lf 1004411579561197604) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 3187075) (lf 1098999263142838284) (lf 10268876947)) (node (lf 103915996995749) (lf 109961363685400) (lf 9003056054142271029322) (lf 103915996995749)) (node (lf 16711868617) (lf 9150666023434607001652) (lf 16711868617) (lf 16711868617)) (node (lf 16712130803) (lf 1098976173398417458) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286173) (lf 927848736091652124) (lf 6567788577942053109796) (lf 1286173)) (node (lf 9224227824150620029098) (lf 7600869292068403839004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 1080977173957705806) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 111057050402890) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1006706695) (lf 3424553) (lf 8560054936911655288840) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 981891933633462330) (lf 846767994779959334) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 119852807749672) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738601) (lf 122609640030220) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9731956875) (lf 3277139) (lf 801731996492808204) (lf 9731956875)) (node (lf 11745419407) (lf 109960826781712) (lf 909830491170488380) (lf 11745419407)) (node (lf 12470512453668770955282) (lf 13691846700) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1974511) (lf 1004400584578973734) (lf 1974511) (lf 1974511))) (node (node (lf 3691175955) (lf 878287698908119056) (lf 6936723450620822208532) (lf 3691175955)) (node (lf 9002857885867424759956) (lf 109961363849240) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133398278171) (lf 1116994970222854202) (lf 51133398278171) (lf 51133398278171)) (node (lf 1693423836756607080) (lf 120959098355804) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 103914654638229) (lf 13423370280) (lf 9002776810074652622884) (lf 103914654638229)) (node (lf 103916399665309) (lf 963856087936139292) (lf 103916399665309) (lf 103916399665309)) (node (lf 843877) (lf 122606552866852) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 134148203995216) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 1098979473275912200) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 13691846851) (lf 828760199379959850) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 963883575726948392) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465800) (lf 1004400583371014164) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9731956873) (lf 3490145) (lf 882803388063301644) (lf 9731956873)) (node (lf 92487031301390908245950482) (lf 927851484065415184) (lf 111063023091786) (lf 92487031301390908245950482)) (node (lf 2007261) (lf 1080987063388209196) (lf 2007261) (lf 2007261)) (node (lf 16577880275) (lf 1044957720237375526) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330320810210796666888) (lf 878297595049787416) (lf 9002812830075578630164) (lf 10330320810210796666888)) (node (lf 135801968320663) (lf 8265105198911463276568) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 123158993305664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 1004418178241675324) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614215221262) (lf 10939269164) (lf 990893084097871908) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 7896134290838605381660) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1004393985495842824) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 765686706262343688) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 8559955857719852957704) (lf 1204359)) (node (lf 2214797329) (lf 98966985769012) (lf 8560199067492894195748) (lf 2214797329)) (node (lf 15369543813) (lf 819750793317302312) (lf 15369543813) (lf 15369543813)) (node (lf 15638241445) (lf 1098953083654496264) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3227973) (lf 8560280116893024223240) (lf 1138699)) (node (lf 25841543503883) (lf 981897979403911246) (lf 9002893906963499352106) (lf 25841543503883)) (node (lf 43435743043599) (lf 837768490630152236) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175112397) (lf 860278799299035172) (lf 16175112397) (lf 16175112397))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 1098981670956531724) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 83565836828696) (lf 1098981670956695612) (lf 64324987412517)) (node (lf 14430036119) (lf 1117002670831239220) (lf 14430036119) (lf 14430036119)) (node (lf 16712114357) (lf 105015709941810) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107144219) (lf 89620667007004) (lf 9002893894868871446548) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 112160655376412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843421) (lf 1008923977697722454) (lf 1843421) (lf 1843421)) (node (lf 2007261) (lf 1044957722250641476) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 7231871349203642138632) (lf 4630618117)) (node (lf 352291) (lf 927841589735833654) (lf 828760199111524390) (lf 352291)) (node (lf 118211393151111) (lf 1008906378532012072) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 105015977410572) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887580933094851559428) (lf 3359055) (lf 765702099425329164) (lf 9887580933094851559428)) (node (lf 33538124849165) (lf 1117024659922944112) (lf 8560136024794692288562) (lf 33538124849165)) (node (lf 62127843434513) (lf 109963645501484) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 122606553006116) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537345173) (lf 3383707) (lf 828752501322055700) (lf 10537345173)) (node (lf 103916265447589) (lf 1008889885857513496) (lf 8560280157574954451026) (lf 103916265447589)) (node (lf 2040033) (lf 1008916279908368438) (lf 2040033) (lf 2040033)) (node (lf 16577880279) (lf 105015978426428) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237069837) (lf 1008913529384468508) (lf 7305658340891777351716) (lf 51129237069837)) (node (lf 1548349) (lf 9150395794262824747036) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1008926176989413466) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 990902975072010314) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 7231925392399170682888) (lf 4764852231)) (node (lf 125356406513826) (lf 13691543616) (lf 7453367402570055188518) (lf 125356406513826)) (node (lf 15638012041) (lf 13691846696) (lf 15638012041) (lf 15638012041)) (node (lf 13282196222757368004648) (lf 127556167467020) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11745222795) (lf 3424599) (lf 1044926379994693644) (lf 11745222795)) (node (lf 16174669969) (lf 810727101253910544) (lf 1044938479991849020) (lf 16174669969)) (node (lf 14698569875) (lf 123158724870188) (lf 14698569875) (lf 14698569875)) (node (lf 2105585) (lf 860290894061338662) (lf 2105585) (lf 2105585))) (node (node (lf 10268893331) (lf 837759150552727568) (lf 9002758786880050085908) (lf 10268893331)) (node (lf 1499191) (lf 927851484602286104) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 1008918479200059450) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905775456441) (lf 134153237889140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990895282853224602) (lf 117653516083240) (lf 7305712384087305895972) (lf 990895282853224602)) (node (lf 103916332548252) (lf 112163609083932) (lf 103916332548252) (lf 103916332548252)) (node (lf 942183) (lf 122608834625599) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 1044950569250971730) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 7748479262460251439112) (lf 22541666230281)) (node (lf 127005875364007) (lf 119860190535770) (lf 9002812842170206535722) (lf 127005875364007)) (node (lf 120410416439435) (lf 1117005965339246632) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266891) (lf 882810540257738772) (lf 8255266891) (lf 8255266891))) (node (node (lf 1543675923) (lf 3260771) (lf 1044932977064558604) (lf 1543675923)) (node (lf 133602945179827) (lf 1080973871396290576) (lf 127555697705040) (lf 133602945179827)) (node (lf 2007189) (lf 9150395804158429397038) (lf 2007189) (lf 2007189)) (node (lf 16309182643) (lf 105015709876266) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261025489527685128) (lf 89620398735384) (lf 909828289731313684) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 810733698323644444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1008923970718318656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056427) (lf 1098983325056270396) (lf 2056427) (lf 2056427))) (node (node (lf 1564833) (lf 113260637044780) (lf 7305757420083579682852) (lf 1564833)) (node (lf 680003) (lf 8855446047466539712540) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 122607895642120) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 882780298318807048) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 6051198663690790535176) (lf 90119)) (node (lf 1826971) (lf 123158389325868) (lf 8560136017098110894116) (lf 1826971)) (node (lf 1613893) (lf 100059182366760) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1004411577682149384) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432583) (lf 3326269) (lf 8560172030501967134728) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 131954818703472) (lf 101166478917674) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 1117012562409111592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925323) (lf 1004413777510744084) (lf 1925323) (lf 1925323))) (node (node (lf 5570256915) (lf 3260777) (lf 111063023042572) (lf 5570256915)) (node (lf 133602945163411) (lf 1080976070419546128) (lf 1098999267706437724) (lf 133602945163411)) (node (lf 1761367) (lf 900822192135553076) (lf 1761367) (lf 1761367)) (node (lf 1675405039932162100) (lf 882810541734133802) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 12416393367) (lf 927831143637172248) (lf 7231970434992514236436) (lf 12416393367)) (node (lf 136901614280857) (lf 927827290380107804) (lf 136901614280857) (lf 136901614280857)) (node (lf 191321265094684) (lf 117661436018774) (lf 191321265094684) (lf 191321265094684)) (node (lf 16846250203) (lf 909834883244310596) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597579) (lf 3424537) (lf 6936714436824497684488) (lf 1597579)) (node (lf 6510092321) (lf 927848737702264884) (lf 9002956954059747770404) (lf 6510092321)) (node (lf 56630687883271) (lf 963865983540641832) (lf 56630687883271) (lf 56630687883271)) (node (lf 15369543845) (lf 90166329114636) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3211591) (lf 765693303332175884) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 1117005970372755534) (lf 9003056036550084984874) (lf 90068884478223274941366282)) (node (lf 100949364644899552838074382) (lf 963869282075574316) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211051) (lf 105015709827108) (lf 7584211051) (lf 7584211051))) (node (node (lf 29139004497941) (lf 3252619) (lf 115454224498700) (lf 29139004497941)) (node (lf 64324987297813) (lf 963853888912687128) (lf 9003056046445689634876) (lf 64324987297813)) (node (lf 1843415) (lf 1080976072835465268) (lf 1843415) (lf 1843415)) (node (lf 2007221) (lf 1004411580500721714) (lf 2007221) (lf 2007221))) (node (node (lf 14698127515) (lf 878304192388087836) (lf 1044916484390387732) (lf 14698127515)) (node (lf 103916399583387) (lf 1080949679992438812) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810637) (lf 1117012567778066522) (lf 1810637) (lf 1810637)) (node (lf 1056887) (lf 108858027147334) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 6567806576947399835656) (lf 11074084997)) (node (lf 1466531) (lf 1116992774085738550) (lf 891813892429758502) (lf 1466531)) (node (lf 8486466154191170060422) (lf 981886979388424232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 108858027065356) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3244369) (lf 909817289648668684) (lf 1171471)) (node (lf 25841409253391) (lf 702640709391581200) (lf 9002920932959310135346) (lf 25841409253391)) (node (lf 1513271053890756624) (lf 1116994970222805036) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1974385) (lf 1044925280483532836) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 3539327) (lf 7748371182666264117268) (lf 10537312389)) (node (lf 134702591025301) (lf 7600869289869380583448) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711950537) (lf 8855401025763917086774) (lf 16711950537) (lf 16711950537)) (node (lf 9150697582724241866934) (lf 122608835559494) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 10939105320) (lf 828755800930730020) (lf 51129237020685)) (node (lf 33539064504349) (lf 7600896313666168111132) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695248) (lf 1117024662674407536) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023663) (lf 1099000918181838922) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 846777894142705672) (lf 11208302727)) (node (lf 30239724216359) (lf 119859854393408) (lf 8560181054193896308774) (lf 30239724216359)) (node (lf 58829174300683) (lf 136352864600104) (lf 58829174300683) (lf 58829174300683)) (node (lf 136904835915977) (lf 134155384815628) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 3244381) (lf 93463857414156) (lf 1187857)) (node (lf 1966224) (lf 9150395787665754980368) (lf 990899682509815876) (lf 1966224)) (node (lf 1728661) (lf 119860458373164) (lf 1728661) (lf 1728661)) (node (lf 7986896947) (lf 1004413778718703654) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159239) (lf 963877532305375248) (lf 8560054943508725055508) (lf 12282159239)) (node (lf 135802102669491) (lf 927853683625541656) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 113263120072768) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 891816086688284732) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270351) (lf 95662008287276) (lf 9002812838871671652388) (lf 270351)) (node (lf 1564859) (lf 1117002669220626460) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 127558314950719) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105569) (lf 1098999263142862940) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 828743704423596040) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 878300895061114926) (lf 7748515306650433257508) (lf 1826959)) (node (lf 1459221259480481796) (lf 13690568744) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258149) (lf 990866691188293640) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 3440961) (lf 9002902895471056437256) (lf 110511187435657)) (node (lf 57727112241161) (lf 119860459233370) (lf 7231970447087142141994) (lf 57727112241161)) (node (lf 120960038027460) (lf 810743593928343596) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846250187) (lf 1004418175557320724) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013707411) (lf 3285391) (lf 127555697704972) (lf 12013707411)) (node (lf 8929061900174174208146) (lf 702645107706527768) (lf 882808886426894396) (lf 8929061900174174208146)) (node (lf 12617996332616565440534) (lf 112162266153012) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114419) (lf 1004413778987139114) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416393365) (lf 1008895936929988632) (lf 7748479269057321205780) (lf 12416393365)) (node (lf 1116994424628740248) (lf 1080949679992406044) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14832853197) (lf 136353133691000) (lf 14832853197) (lf 14832853197)) (node (lf 2056413) (lf 945863686705791044) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1089541) (lf 3375389) (lf 738665111048454152) (lf 1089541)) (node (lf 10805780625) (lf 1080962877555081268) (lf 6567806593440074252326) (lf 10805780625)) (node (lf 12027736550504384708614) (lf 112162266054696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 105014769303564) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624369291) (lf 3342663) (lf 882786895388639244) (lf 13624369291)) (node (lf 1053944579064422562) (lf 1008926176385433690) (lf 909828291744579634) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 1116991671687872556) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449960527) (lf 882795693293994020) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836931262867980292) (lf 3473785) (lf 1044950569250865164) (lf 10182836931262867980292)) (node (lf 101716973740197) (lf 810731499300421656) (lf 8560280149878373056580) (lf 101716973740197)) (node (lf 15101255881) (lf 9150548929844295155764) (lf 15101255881) (lf 15101255881)) (node (lf 8121147447) (lf 1004423675128807474) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 112161126055964) (lf 8560280123490093989908) (lf 14698111115)) (node (lf 138001260109979) (lf 810733699129049116) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 963883583645859918) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 1044957722384859206) (lf 974943) (lf 974943)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 7453250292487068925960) (lf 13221798021)) (node (lf 29139809902597) (lf 927843788759089210) (lf 1044936279760633894) (lf 29139809902597)) (node (lf 110514274869385) (lf 13690732584) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500754985) (lf 6375997452) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3154239495) (lf 3162451) (lf 1044925280483049484) (lf 3154239495)) (node (lf 11745452199) (lf 7600761199080276983824) (lf 9003056040948131495986) (lf 11745452199)) (node (lf 12470512453668972421186) (lf 123151745286188) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1657395039200723024) (lf 860280998456541222) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1237015) (lf 113260637044803) (lf 6272640663966070390804) (lf 1237015)) (node (lf 134702322458773) (lf 9150395792063801491480) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 963872580610555962) (lf 1794139) (lf 1794139)) (node (lf 1693423836756623476) (lf 14966784080) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85837127663781805736280084) (lf 10939269160) (lf 7748398213060121411620) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 109961632284700) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821469) (lf 8265123247394833252438) (lf 17248821469) (lf 17248821469)) (node (lf 1958079) (lf 122610311200848) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 101164197216264) (lf 11208417415)) (node (lf 56627600613383) (lf 131954482479168) (lf 8560280133385698639910) (lf 56627600613383)) (node (lf 12175328519691862294538) (lf 123158993305640) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465828) (lf 765693306889125908) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10035172900632860393480) (lf 3375457) (lf 1098971775351734284) (lf 10035172900632860393480)) (node (lf 32439150206995) (lf 112159850233872) (lf 990900782021443654) (lf 32439150206995)) (node (lf 14161584277) (lf 1008919572671741996) (lf 14161584277) (lf 14161584277)) (node (lf 16846332147) (lf 990896932522786854) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 89620398538776) (lf 7305712375291212873748) (lf 1253401)) (node (lf 100617327796375) (lf 1080976070956417048) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 136352864600128) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018041) (lf 103360469008444) (lf 17249018041) (lf 17249018041))) (node (node (lf 188431) (lf 100066497314860) (lf 909828290805055524) (lf 188431)) (node (lf 1441222253865320508) (lf 1008918477186793500) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1876163) (lf 860268901815189512) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 666607512983797768) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 7453151213295266594824) (lf 1335429)) (node (lf 2214830097) (lf 981891932828155950) (lf 8117459195324550135844) (lf 2214830097)) (node (lf 13490495621) (lf 131948911886376) (lf 13490495621) (lf 13490495621)) (node (lf 1908965) (lf 1044957718224109576) (lf 1908965) (lf 1908965))) (node (node (lf 900803497552822404) (lf 3547567) (lf 8117513223126915891208) (lf 900803497552822404)) (node (lf 1333122667058069512) (lf 136353133650040) (lf 8560136020396645777450) (lf 1333122667058069512)) (node (lf 61028331806791) (lf 112161863352364) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175161549) (lf 1098983322371915796) (lf 16175161549) (lf 16175161549))) (node (node (lf 12013756563) (lf 3482023) (lf 945859281344233484) (lf 12013756563)) (node (lf 33538661834773) (lf 918820096091324440) (lf 945859281344397372) (lf 33538661834773)) (node (lf 16577650899) (lf 981894682009878580) (lf 16577650899) (lf 16577650899)) (node (lf 16443662517) (lf 1044928579018416170) (lf 16443662517) (lf 16443662517))) (node (node (lf 6789122479188201341064) (lf 1116982327987077144) (lf 882786896194338836) (lf 6789122479188201341064)) (node (lf 33539064487979) (lf 837755296490553372) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733389981) (lf 1080977173689270350) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105565) (lf 1004423676336767044) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 6272640657369000624136) (lf 4630585349)) (node (lf 1335331) (lf 837769597188259894) (lf 8117333095634495160358) (lf 1335331)) (node (lf 127008023060679) (lf 1080962874132037672) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 122607492284428) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888523) (lf 3260747) (lf 1044916484389896204) (lf 24740957888523)) (node (lf 33538124898341) (lf 1080987068958376032) (lf 1044936280565940274) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 927841584031383596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 909817291058266148) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312403) (lf 3219847) (lf 1099005860212703244) (lf 10537312403)) (node (lf 103915996995733) (lf 112160386940952) (lf 990907372917112912) (lf 103915996995733)) (node (lf 14430052505) (lf 112163609296950) (lf 14430052505) (lf 14430052505)) (node (lf 16712130791) (lf 1098983324385181746) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 981874339434151964) (lf 828753601907441700) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 7896017197248293535772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 1117005970976735310) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 122609103142986) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1543577607) (lf 3457321) (lf 9002776794681489833992) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 1008908582051905594) (lf 7748479278952925855782) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 123151745286184) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 120959097602060) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956871) (lf 3293523) (lf 101166210138124) (lf 9731956871)) (node (lf 16040452263) (lf 112159850037264) (lf 103366441697340) (lf 16040452263)) (node (lf 14698602707) (lf 113263120072748) (lf 14698602707) (lf 14698602707)) (node (lf 16175194345) (lf 101166210342950) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838659603) (lf 89619861667856) (lf 7231871355800711905300) (lf 5838659603)) (node (lf 9002839869819446395028) (lf 112160387104792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 67626206978123) (lf 112163609329722) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130805) (lf 122610311954524) (lf 16712130805) (lf 16712130805))) (node (node (lf 846764701413228692) (lf 13691543592) (lf 828760198977306660) (lf 846764701413228692)) (node (lf 12685107381) (lf 1008892084880932892) (lf 12685107381) (lf 12685107381)) (node (lf 876645) (lf 122606687084582) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 134155384815696) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122313) (lf 3424565) (lf 7231970428395444469768) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 113263120769102) (lf 7231925411090868355114) (lf 88859811120682653817520134)) (node (lf 113813212455051) (lf 981897974504865832) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621449416) (lf 101165002383380) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10805715081) (lf 3514795) (lf 891810587452260364) (lf 10805715081)) (node (lf 92487031319405306755432466) (lf 963880281084444688) (lf 1044946176573243466) (lf 92487031319405306755432466)) (node (lf 1810581) (lf 1117015860944044076) (lf 1810581) (lf 1810581)) (node (lf 16577880243) (lf 1098983323579875366) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330320810210796666888) (lf 878300893584719896) (lf 846777894948012052) (lf 10330320810210796666888)) (node (lf 7010591510958326464662) (lf 8855401009271242670104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 131955086458944) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266907) (lf 1004423675799896124) (lf 8255266907) (lf 8255266907))) (node (node (lf 1319067) (lf 13423108140) (lf 1044936279626416164) (lf 1319067)) (node (lf 565315) (lf 8043708243428550230044) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1004396184519131144) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 801715503818178568) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 9002677715489687502856) (lf 1335431)) (node (lf 4362346521) (lf 109963243708468) (lf 1044925280483409956) (lf 4362346521)) (node (lf 8412634141899923931268) (lf 837765192095219752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007269) (lf 1099000913752653832) (lf 2007269) (lf 2007269))) (node (node (lf 1812045835) (lf 3260741) (lf 9003001974662858768392) (lf 1812045835)) (node (lf 58827026571307) (lf 981897981551394894) (lf 1044928579018293290) (lf 58827026571307)) (node (lf 61028197556239) (lf 98960341893164) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974477) (lf 1004393987374891044) (lf 1974477) (lf 1974477))) (node (node (lf 1220629) (lf 3195253) (lf 107757508788236) (lf 1220629)) (node (lf 64324987412501) (lf 810731499300388888) (lf 8117513251714218213436) (lf 64324987412501)) (node (lf 16577650839) (lf 927853685504589876) (lf 16577650839) (lf 16577650839)) (node (lf 16712114405) (lf 122607895986226) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107389979) (lf 878297595318222876) (lf 9002902902068126203924) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 927827290380140572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 1080981571735781462) (lf 15101304989) (lf 15101304989)) (node (lf 2007229) (lf 1098986074036666436) (lf 2007229) (lf 2007229)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 747672310303211528) (lf 2483200005)) (node (lf 417827) (lf 963877534855512118) (lf 6936777503711955402790) (lf 417827)) (node (lf 127008023044231) (lf 1080963973643681832) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 122608163454988) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652990688889487364) (lf 3490127) (lf 101166075904012) (lf 9887652990688889487364)) (node (lf 1351112876580225060) (lf 1117024662070427760) (lf 9002857882564526833714) (lf 1351112876580225060)) (node (lf 62128917192721) (lf 112162668757036) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 945846088077295652) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516071190661) (lf 3408255) (lf 6936714443421567451156) (lf 99516071190661)) (node (lf 103916265447573) (lf 1080947480969183256) (lf 9003002015344788996178) (lf 103916265447573)) (node (lf 1843353) (lf 1080973873946427446) (lf 1843353) (lf 1843353)) (node (lf 16577880247) (lf 122608164470844) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143888187405) (lf 1080953531236483100) (lf 747687703466000420) (lf 18143888187405)) (node (lf 35738222026805) (lf 6863008536317934354460) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 1080983771027472474) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 1004423676739420234) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764917767) (lf 3309867) (lf 7748434226463977652232) (lf 4764917767)) (node (lf 125355399856260) (lf 13691805760) (lf 882796791798988838) (lf 125355399856260)) (node (lf 1044945627757707400) (lf 113263120072744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282196226605860044840) (lf 127550328922124) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13892706443) (lf 3490135) (lf 1098969576328445964) (lf 13892706443)) (node (lf 1425552) (lf 109960826814480) (lf 1098981675520393276) (lf 1425552)) (node (lf 8929206034056095482002) (lf 131954818023468) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952553) (lf 1004406082137194534) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893319) (lf 107212047908880) (lf 828755799856988180) (lf 10268893319)) (node (lf 11437512784544503578646) (lf 963880281621315608) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 67626072629275) (lf 1080976073238118458) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130745) (lf 134155385372788) (lf 16712130745) (lf 16712130745))) (node (node (lf 990895282651873428) (lf 119857706909736) (lf 801730898994544676) (lf 990895282651873428)) (node (lf 532543) (lf 927851484870721564) (lf 532543) (lf 532543)) (node (lf 843843) (lf 122609103093823) (lf 843843) (lf 843843)) (node (lf 8657969217) (lf 1044957723190165586) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9739988966106397196292) (lf 3522871) (lf 8117414143935113560072) (lf 9739988966106397196292)) (node (lf 127005338427527) (lf 119860190797914) (lf 846777896424407082) (lf 127005338427527)) (node (lf 8634058124478226456770) (lf 981902372551442472) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 882786897200971796) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812111379) (lf 3309923) (lf 1098976173398310924) (lf 1812111379)) (node (lf 102816485367955) (lf 927853683088670736) (lf 134152767570000) (lf 102816485367955)) (node (lf 16443482309) (lf 112163609231406) (lf 16443482309) (lf 16443482309)) (node (lf 9224480056519836713138) (lf 122607895920682) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261025489527668744) (lf 107212584779800) (lf 101165002522644) (lf 1261025489527668744)) (node (lf 9076653868811560468630) (lf 837755296490520604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1080987063388209216) (lf 1810525) (lf 1810525)) (node (lf 2056411) (lf 1099000917242314812) (lf 2056411) (lf 2056411))) (node (node (lf 1826977) (lf 113262784528428) (lf 7453331372673524531236) (lf 1826977)) (node (lf 1614019) (lf 9150593952646429409308) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1004406080123928584) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 945830694041518088) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c141428984860a22159c24505650c261238308861b091c18644df880a137a140c2430501111e20084468a4b16f4292437787d20dda1bdc3e906f50c4612383108617091c185430f848e0c3a15ac245056911262008448888b1004222444188021102221c4010885120e2018482890b100c242544d8d6e4d622bec5bb0af915e62dd85788aef16ec2bb457b8b7615ea9a9c40326a5174e2dc85d2a8531004a265409848a5022302c60528510d3e312834e84c3090413041e1848e0782458c3e9116151a608082f527d204baa33c17928cb23c4413c92d104d0a163238284a8c701042085461a7e21042a2fc103081d21564968854a8bb21f446fc8f711bd21ee496887aa8b71c24a2cc41128af228449154558202103a168c2d101520ac2a29c6450c7a1dcaa28c6950d36181aa27c1af26fd513603986470891512e12387810ef60c4206ec0e101ba00b2a24c0190bde097aa23c5f700424f2aa22c5b10fc21722a21c241008e50742f4825ea88306bc06a8210906b185c33941cf843623e40e78897106950ae113942aa87f08bc0cb543d8f020ed22e6c5b10b991ace35a86b30c0d50ee1f4816106ed50e6478892b925a24aaa19d433286f50dc0e481cb1fdd50de80d81c5200150d631e866ea86740447fd81c720fd50c60338045012150be16782aea7df0b5c36b82e0998f189c9f74bdb90de2262207c3f7008204b49f8840e979b331c5ed8bcd07822ea2a16c7e5276e506c303542b8b621f842e48d55a77e0fc2669c4030d26181a663cd5519a60f0c66354298bee008414343b787ce0edaa13c1f70402065a430c88910c1509600c80210121508ea0d941ca8430074048541f862200b415581ad077150760338286a837191432087d285eb08fc17a54198452065a6aac3c9079e3552a0bc781076d35866bc8bf3078635829dbc7e5276d5056311825e92132424404c8ed1011504e022818d012d504606482cca81f08ac1ec85ad28150ee61f383b8a81b0f9c3c083b8a81706940ee54098d2602c415942638482189419d8262a7f74feca0054078476016413c54058c1a1972a01c6c10d7a181aa00c23d01420aa29ffcaf317ba02e466a53fd8c1a103a9fdc85910194fe6025814ca6d70fec33f936b27e94fde1f386ef0de60ed29fac23d014e0aa2450c8ed11410986313804f04c1207e476881ea7e70fdc0e3939527624fc64518821911220829f7c04f04bd4d6e323935aa7c3185c31e93ce84ff1f143e0827f05b51ffe35687fe869f09041a793e0a7db03b458253eb90b220fa9f4c86f10354f9e9e787e30fa51db620085bf0b7a11223aec75d0eda1f4a9f2c0a7054d21be49a886ea7c709041a193e1809609829efc0db01f14f7608d84de86bf0f8c1af440d806e103403f88039006226a9ddc3df27754f6e01b840ca7b3100403680e508910a16121807305ae0a129ebc36326b50c1e016815f060e0dea9eac4bf09722bfa9e9c88b10d324f443453d183fa083407c4831927220c29e7c77d0ef6181a9e6c58119cd4f2e1218284a6b7090c9ad53c98c321c6c33753c7833a15829e2c6ad0da112ce2df80e509654f0e3c184db0af14f062d882272776172c9dfc89311eb23dc47a53bd87c64eee11383f2a7731de40cf839c8f130f9c3c493b78d661f4a9dac04d083d4ece38d87a283c31bf408d830c83bf077c0fb81e0a7630c7c080812ea75f183c12b53ad8c6a018421753aba69a4ea604093a79082200e49b8802a74b05bc04153a39132103a9d0c2c501ce0b8a9cfc7810fa54e7646d893d10454e6e148934ca7331fbc44c440987ee10229cbc23906460adc12c441187ee10423fac7f512421c2a458c74502d60dea12ac8b1126a22620c4c03d047a0ae430a8254830306240c08210a72b18440208410a7271b6436987d2a723040c097538f8c260c9c12c538d843607d42e48837127a23ba9c5c3fd0dc6040c26a5389825e4e1e422881d921e20729c2c1530e5a05f43a99383905623dc498538190f224f4494537f8efe15e204dc61d04b9026604d801101311dae3ad876b0fa54dee20186930162120a9b8d371232a0d148bb537186960cf48c2410d86960cd48ba4005800a000c9bd410b821a042c108484ba6e2212a259c6c309654df62df86c3096d4dee37282f4a6f3057c10848538b7e12ca3fec7fd10a522b647688aca6ef1ecc368893b127a24429bac9351161229631293668fdf1fbc4525373914a4dc649a890290b324d442c536f914e22ca46ac7f511a92416316842c8fe31fc448248a78fe2229a12dc2410686096a9b6c8b5124e234a438c61d04bd2136426893710e14dae23687f910bd22e6120825a8ff31fe445c485b909a24dc42d5369831e053212fc24104bd21ce49a884a90bb21cc493885ca6cf090413153658c5e19729b1c8f3102b245c40a5361845607620afc16702ca00b20aec15f02ba00b29afc77f034e15e29aec0c901e54d6e0398286a6b316ec23984b287e30f7c1f847ff91e61ffc48a86cea6af02e4077535583f208040ee53538346069c242535183f6080c0ee534fa60e0c8c8fa534d847209529a5d34b269a0c6419191d6a69b47e418a92b8a69747a4954831d25bd4d266c584bf15e54d1e95891f1062a4b5a205c3f708154d169a29347006200d48515347a68a401c01d8feea68b00cc01c803f1fe1) (ReplayFast.packedGroup 6 0x1ac4165550b80964d9aa84c65d2a0f1fc442055058ff220eaa81c7c705b54f160258196927f23cc48a881511de21a406486ad278a24fc14780f2aa030f3c65754ff8fd6174aa7ec689055d52ae3f394aaa9f7069c5a754f9844e528aa7bc5cd29eb51940be4147828e0762a79c7df29b953c63f394c2a9df095ca76c849114553ae1f894e9a90205f2a73c15f06f9129606984a4a9cb1e2c2be54e38e66056c28954e182c20dea078c3f1295e03c2a6fc6ad29bb52eca6dd4910d9d16862d094d98d3e34a2a6bc19f0ef20e7a2b0c19f0ac153560b0837ca9a718f4a6754d18866181aa67c067279553360f1839ea9971faca4554c7832a0262a58c15302f9167e2cf85d2a92f069c2bd54838c8e111a9bcc20301f116863cc83bd1a6a34a42d083d90b5a3444a4187df1a66089c1f88893111623d443482e71a5f34441138d350fbe32bc68594b105c217341f5822b01f228d451984b91a3a34b4044808d0b7e1b0c25984b5281211dc16d802d26b606849bc4c398d56531c67e45a19a6a34a468887df077a2ef4a5d85a11a660864a5b8bbd097234b42d394970b0234c43bf84730af606c41ee4b4f88e615ea2d0cd290b4230e469a8d11177a08641de94bb111e209c2e9823104662d3c573807d02fa34740a9852f1a5d5326114813d03b1531e69694c588e612caa42d4850d9d168e11685a30ba5530e11994c18b36174aa5fc473297b06c43c5857aa9770864a5954b9a94e52de44994b591ea1732a59c7df07e152c606380d919fa1ab414d82caa95f205c44954ad844e1f841f8888d057f219415f54ab8b4a520aa54c3f10586219c44854a78fc20fc2a52c04726cd528e3f083f1277e172aa50c69f1a69527e06d944ca93b5214368549b8c3219caa4cc9150da1525e1de947ea92b1dfc2bd549387e2524644a891aa91f1fb444c548d8466174aa45c233284716742e94831808e508a412c8311049522640a88f30b99521e08f81d8a90b51e42e65483845a174aa40c82b112551fea158d10a8fb167c0ec547b8b9651e647a8918a8ef1ac416654758c7a5072a39c8d5113d51c644d87f10cb251be36382e6a6c74d8c079546d8a763472a35c89311ea5112a20c8a1107550be430883ca85b012ca11c61d26cd507e311825ca82302a40588852a7fb018c0328210a7e71fdc41d53e58c2e19ba9f0c1f51201206607886cf1032246a9edc6b709694f1e00d8090a7831844a2d53bd8c2e50d29dbc0cb01e54ece02388b8a76322041ce53af82361bf418753a3848650b29cbc247283d4e3e30893a2860f0fa4183538d8b624e329b5c243284510361fb840ca6bb0f7c9e05357842e4d5a4a3c5bb2881251601b93fc8efb1df49db4943814e4daa4a0c243285d24fe1f29410927b090c9f0493987ee4f6a49bc04127e524d633f93e4925b16cc9e3490587f22412493c03f271d24863099396922f08e49d748f78fc24ef2476c0412761238e3f193b2821b0d2408642538472094a1f9c3df07e50b2e1f282ca855308f415442a7847a0a9a238c3fb08e1225e111935c8b9716c42e5442987f210a2217c3f9085d0d861f1836084ef08ec13b4273847609ca13ac23b04e909e611d8278859b0f94166446d87f611b212bc23904ad096611c825885f308fc17c42f7847e0bda1f7c3df07dd0fb61ef83ec89a70ff4269442b87f210aa216c3f90859133e1fe84ce89a30ff426845618b661582251c5b7094520e644b8838912b225c44a487f912e21fa416c8971059206644b881883eb23dc0fa483391ee20ca45fc8f7117d222647b88e2902f23dc40b482b91ee20aa007c889001d221e44488869093222442448139112204a405c88910151fde47687f6919723b4465481191da204246bc8ed11ad245648b891490cf245c4334857922e215a43bc92d10ed237649688dc8d0324e434048839272220a432c93910c923f649e88fc8ff724f43fd48db927a236a45ec93d1179220649e888090f324f443c490f921e2482474c90f11d1239e49388e6918f249c46348b5924e22d2407c927101d231649b88c491f724d447d47ed926a1fb2467c935119d1ece4a187b29277251c3d9490d927e1eca480c9450f6523fe4a087b291fb24ec3d94681921a1a022f3c8fd0bcd23ee47d85e6907b24042f3483b91fe179a0fac83b03e920e641e81f4906f20e40fa47fb906e07d2007c7fb001d1fde3fb800e8fe71fcc00747ed8fda003a1cdc3e107350e761f0839c873f0f841cf45638b66158a286c5b50a1914462da85108a1f16d428745138b6a144a253c5b7094d12962db84a488d70fec235446f87f611ba234c3fb08d113561fe84d48b9316c42e445c78b62171a168c24505a1513e2dd944ea88b089ca22543d87ce50f29bfc5bb26fd5076121941c99a70914669541787ce505a9ebc64727ad4fd63f093ba84ff19fc9fa40e181c209fa9eec6fd27b94e561fb9394a7730f849dc409b8482026a9d6c3f927594ed61ff93b4a78716ec9e1535f8b324d7a12dc04b04b50b6e1f582da84bb090412e44b78b7e12da156c24505590ac612282b0855f0914157441f87fe107a2bac5bb0ae9121e20184868903100c240447f880611fa258c5bf096112be2df84ae896b16fc25a437987d20de21bec3e906f90dfe1f4837e87770f9c1dd43b587ce0ed21d9c3e707650a1e12182868507)) (q (ReplayFast.packedGroup 6 0x17a4aeec5f30d45576e08487ecabb3043c18855d782a655249c1d38302f157563908772aba7016c041559787d2565aae8c0432b9f549412b55af87ce0fa47cf95af1e45573605080beab970e5c65e55c987ce0facae3c69301620ad2ae2c8df120156d6008841eab1b19fc23654b5a96a21f2a84c1030dc6134a9d3c8d511554e1e3079509122d3bde9d3934c9dc316dc06981f49d9f040418d93869d3b1fdc4234e6b8c8e01cc14444ff89fe39ac74e84fb1dc13a7676795b51d3a56341898ef38c2a010ca9282589ddf028c423881101853bae31684289db31454769c069088d38ae053867f08dd13fe7698845121e13fc76c8e2b1ded3b66ac683132b8938ae71584f51ddd13feada8e9d1c563bbc30a86131dc213fc77b4ed39d9e56d474e803f047256341898259124e185477b8ed91dc138aeada8e9d04723bac77b8ed31c56249a769ceeb1dee3b4cada8e9d0c2656341898edd8fea211276cd5b51d3a00fc76e860f1de63b643b386db2b67115c33a4eddab6a3a74ac6831304b256cc76e83411db13baeada8e9d007e563418984f91dc2185477588471c560962775d5b51d3a3bac01f958d0626207c09781c90f3e3b72ae2ced30e1556f60e2812e9d9f56d474e8e2bab623b3c15c8e2a9da71b94ade8ed29dd7040c0808eeb1da6570e1f383e90237046c37e8310ab83116cadfc049083d56f61f383e90dc21b8c188811b1dd556ee1f59592ab73210c05f55b3ab6a3a7415b95b2ab6b56d476c55b78026097aadad58d067a0d1419783431dba3bdc7698e6b1c5656d46638ee0ab6b071437281012b1a0c4c476881b10de0bdc1cb95b39d9e56c61f383eb29f956be379830aab5b02840614843901e210aa2ed45d2ab54e1e0969387122d56ae3a4838cab5318b4ad3c05b085d569601f95a3825a4e1c12b55a18c5a5012acfc63b088d56764878844ab370f9c1f4830b061217b4accc01526cd565eac5838aab2b1b9438455938db60b82ac8d45d0a255636ac683e91db2563e2a28388ab1b0fa41c58ed8ab171ef41f487cb0ee6063c1c45589808e2292ac3c3e907d656160338280ab0721e444555818fbe03c611180f09b2f365cac08d95097a2beaac0c4bf09722bd26cbcafd1b2e12ec6d4557f808655f620494ed2699543e37d950eaaf745fc97f832723e155e601f8252aaef1faca4655758e261c8ca0155738e5a054c289557184560772ab7c059006e020c401840aaadb1cb40a987d9044205e4411882b11b624c42898753084255ae325845eaad306c43c58578aacf035406b802caacb068c0d095638116021c0165561a6ae52bea5783f2aabf1d0c1bf555d88261412aadc73302b60d82aacc1530e5a1442aabc84910792ce625c8b389b3336b425c8d98aaab12e45f2555382a21cbc1b055518e5a552449888f511be17340f28510aa9f05ac292554d844205f2aa5c22129615526396874eaa8f0544aa1411582320454108554583ba502c0d182b29a8305440a98d40aa871f64a7bc22129ed54be1f381a50421051e2d481472a5e00b2aa0c6c301ca12d2a50c15b2941535e1e0829b29ad54fe19c950aaa7b07540855539873e54e41f854a7844e0a6c1e08779033e529ca9dc39f2a73220c44655378d120ac2a8dd3d30595219e1ec951a90c7089ca5347a98ef21582160c29b07820b04431886710d2224416587a907e153460d29416969f169c3bf8473169e1a842ba820309b61a64a6884b0aa2f23f4a8b46758cea17a433b48198fba089440c414182b61ccc0fa887d06bd04d609a814100595226112948901e554c6a9881ab061154d602c8276aa630784a98830aaa671a4415955318df615e2a97c1a1026e0762a88c15303e9540617593b8a9d3043c18454df89be1412a6cc4d70f7e15e20f7c1ef01e55286399835ea8ff11e40d7857aa8db00740a64825904a0732460c83911814d460d582109a6b1ed43dc8d2f8af634b610188529a3b209c41b4c39817e2ef640988a295cf1fc444d4a3583be4d440ee946d01f11686a6c85a0946708b4a7f45a19a6a34bc5738c391a5a2ef4115947f0b4228d45198d1d27be077c0ee946d808a0224a8f4c39987212e4a36547f8b562ef2694d4e907e534461f395109a1701149fe802c99fb10c42574bbda8da34a46888bbd2a0252846858bbd187212e468e8d2d28fe160467e4d0b9a1615fc6888bbd2a0251fa699c8271a63223c1f94d2f987212fca364b4f8efe2d3a685c59d1a6533f669884730826123a657c56b042130e66888caf29be30e411585a11a5e34d416e8cfd2a5e502c0ee8d0b03460f0414d82ad252134be6888c39295634cc1138caf29be08ac2d086c72a5e502c68583c1294e224c4458d2911ea21a4697552f8b5630e2a96c2b7219130e661c8d28aa5708cca94c7e7284530e65de8caf18720f3c68854a38c4a097261ccbbd29be53c4699821b1a22528c2c08d310fc21a7c61c8d34a8db51b4699552791ba23c2a6fcd29212b1a7c173503fa12a40bc146903e8b3f08b43f5859ea9bb0fc40e88833112530e6a6e94df18715496a76841090331aac0658818aa47236c47785cc860709ec181802caa431bdc3a3551f8342068c016551d82a205f21b7c21106de0b6aa8dc1a5281954662e6946502fd545e48886ceaa2b14fc04c55138e7a1f4aa88c785076e543e37b87d2aa1b) (q (ReplayFast.packedGroup 6 0x405c3d0901b1ce6154445d963910c20e9437d85751b113866081804d0092033c0df8e19201e0c8c808831326ea1fbc0098109201a37c46f780090836105c20e801509921e843cc901b1ce6405c24184852ad20c3c2fa950f1c361adcb09901c9ce71544b1c88849c37120c24884a9120a405270cc6e30c2600bc009804d0092040c084900d073a179e12c8845121e184c385439d857a0ae48089631201506fe0678417083a0124027804d005e005433c8687037e0424081900d200e405c1ce883f26ea2214213c4f320350e961898323061e40441ca83a120160ae4a00439d8c2637c46f785fb0be60e741898323061e0c34808900f07420e941b1900b20120ae49a6826f851a407433986710dae1d720dfc0cf0d0e17ec33c86e3082e0124027804d005e005400883fd037e401c80b82390c26028c213883f073a0c4c0ac8323061e0c34808900f072a0e841b1900b20120ae4a00934d285e217c13787f6884f17cc33c83fd119e23ec3f684d30a0e109cb1d439d84b20ae4344900a837f033c34385f30cf21b8c20b8049009e00440df902d01460e7446988b5205e40ac23641bf819e184c0df831f047e1b8c2f3883d9dba249a2f3c0cf037e0c7c15c8687009200bc344904f2c9e108e2799052837f0124027802f037e38643099625084621242f3892705721a2482544239c32184c0278049037e1a1c2f986790dc6106c20b801107fa236441e84d30a0e111c70d84231b0a1aec2574e1b882e00442f98507088e0c9c3438049005e422cb278e1a8bcf00bc70c8613064e013c02481bf0cf21b8c1fe882110924e444938257038e0ae405b800f1ce61fd42f34e738be60124008826f1ce61a24823961d206d423616793ca9ce71e848384e1b89e6423270cc04f00921a1c33c86e3205a0e7446988b5036e221605195fe873b012402784d50aa206da0dfc239047a1a2481041b789e640ca0acc159063a0c7c8034159a01a0c9c81140cf8092592c849804f206a08e4026901f0206386470e841b083a00bc00b8015002600441ff83fd09921a1c242854f1c36216446784d52c2e13442f185d90dc24194b128607210658ccb2490570142500415387ed072a033c8478159061e42841898e73108e207c09781bf036e07d4442839c9c37004c024804f206a013480f8103082e10740178015002220fc84f831b0642419484196491c35427e40d812f038e427ab25c049009a407c017964b2c9e427e279909eac9f028c08181c70aa204bc40d9375119e11bcb26c5e309a90e7637486eb0739592e0088015005e012420e8417009a407c027903500260c6c83283212106592470d80a3108e204406181c70f42427a70dd0750642420c18d90650626386c70f8e7321421b6cb25508f8c7a18ec8228061211d592e33886770bea18dc18783a50eb9592615c90572c8f1a24b1856458c761112b12c2bd2c49590e08181c70aa256b426a88cf101959069c884d5119e206ab1fc103205e40b481980a3038e154426a88d911a6204c45a88e7017a11ac25d8584a05712442498445205558f6ab48486ac77111c80a56398dc619e433f900b05660e541d0900d063a042417b961711af235c43a563789a60024217563586460af412c56338d121e84ab482b2ac630e84159562f864a07149c8562d8efe15d2b15c6890d4558a61679536ac4f1d043034e738c1e09649a6831b051a419483a904506c639cc2fa8286ac4b0c840e2938904b1588e3438482ac431a4c2424e5d86c6397204fc3fd020e027c3f641878326061c108561f8c5a016c21655e78c5a579a9d3c4d5274e2412b0ec363050d58663179534ac0318b432e4e7386260c341b190749cc720840964e5d865a0c3272bc7452a9d38d602182589c5f00ec01a8ffc9c2713fc1f4828d05160e241c5818b0ece384a712d473082138867128f7d1c82010c30a8e5d1cc638d47108e3d1c5e0c6c0808259108e207c72b812e9cc739cc30a80431c6a38f47178e6304b21b9476e4e5d9c4a3df471a8e211cba1e7c7314e5d8dca0c6c27f83eb2c3a0a34ac98e5c9ce7586473983271e6d213630986e504ae0bd4437883e84e7580441f82570bb2175417a884d04e55806439886f2c01587601f86131dba095ab0dc7fb1115537610c94dcac330c7418d8e96ac2f042437584d49caf07243ce8e569c5f0adcad88e2eac2b002c17b56138ee219b2b08c8951265583e10f83f2ac1b1f6c1f9560b90de0bd2b04c55109a9581e22e818d013158163fe88a2ac0309cc2ee82f49efb3df4b008e24ac071b6c35156019c72566e197959aaa4b21cc13a4f7d9efa18547204f7d9efa5492addc0592be15496add8e5c9efb13fc1f383e9051a39040218f7d29d20c4ca924f7d9c4239047be804309fe0a34a92d525122d3df6ae183e707d20c4c193832106161bcc7be87a10a0957fe2a8846eabef18b402d865b010212f421655e780b657da27fc4ff2b0e4f44af355fd8102242432d55fb9c820ae478355f9814e19fc249846cabef124c21655f58c5a196a9b7d36f08d957ce1f582e0ab93153437187490e113e1605080a31e0e57247c255f1806e10444018080abdf13842bd55ed915a20eaaf5c7f5115550be33f942f04fd3b16762860f0c1a3ab2762cf990c2a3b12af4c87b106d579e1f582deabcb040caf1c1c9025d578636386a2abbf) (ReplayFast.packedGroup 6 0x98c5a090091d923f942dc950b167616045a58b3d04962caa59dc5bb16922cec1258b28aa172c44587831d05723ccc78c93e987420f7284fc58116d52d069bb909f27d23ccc1318e6107b20ef49bb8b41063a1e7c7f64b418b7216ec5a58b4916822d0c597819f0ef21f8411382b92a714fa61318e6107b24ddc087830f0dc217b4379950b1fda3b24309803b27d21d24381892311421044a4cc4fb1f394fa61c98f5a84c7098c3e187bb09fa1e8a58cc28b2add098e9bb87c30f761e8c9f48f7b1fca16f40ff82070b7616fc74a81db03920c8418b8b1912da3b2479993dd162e3f7c34c855104c63f0ca41c013090d4dde7ad87c30f764ddca3cc7270f454dde189832d0f3e0cfc19e8f331fda3a5476481010dca184c01f8b4d8cee04b25a3c5af0b7616fc5a48b470b022c445a283d90d3e2d045a687790d5612e49bb542f83fe081ca00c14903b14fa67f285b903fe081c2dd8b4b1692160458884fd0f3e076a9ddc4fd1d292bde57b8f5aa73f034ca865379840e53229b2d0610a09427e8048ec896e7114c43046d18da2172a57bd09f1fa62bdc2a18b7295ef16e42df85bd15ee367425d8d90a13f2dcc10781ff2127065407c508f8fc24eec827c0d30d62546a817c80f100938ce81783f28da351e43684b77901e1fca5bac7df07dd2dce2dc85bd0b7e2dcc5ba8e3316ee12e47e94e338d3e38ca817d499112138ce2de8b689243044426f483d86c60e2218cce610c1a20f471f89211c660c6471180410822228c4108849202e40bc73384f51cb607240978321209d40be71f832504ae413a80bc5bd0b7603ec08181011caa38dc37e84de863338cc7308921107a38fc30681ff040e13dc27e84e703ba399c72a86e3205e1044451889f1016243c80b870b06460c647148e37021e4fe2817ce33008640247144e339cc2183471980431c52424c71d4e339cc238ec18989210c1a424cae78e28924320f43068e3b205e0c4c8498e2900860a341488e2d1bda019c4908e23068e0cc4733908f1c6d248671f90931c52010c84f833306c6399c14082cf082238cc45188491241427e08f8e3f212638a4021831306b238dc08084f50822396c45181c9104204ba849c31306860d141978e231cce38dc020908f8dca422e20887f58fea227a817d02f1bda0a44827d41f1c5140be9d98e2900864ecc714828d1c5a38ec0ca883d1c7e18342de85bb205e388c190904f0e921da4733945b0dc61b9472a8e3720c310149ee504f9c7e1f0c103838f0822228c4248e35056e0d8c71983b70d122502817ce3b032a0114a0a8e29051a38b4816c067282639ce2a08392907b1834739883d1c7640ac714828d052238b46f68195205a0e241c983630e921da471b8e67063a1b94a2d502d86260cfc1a0832d1c46399c71b81010dca1044a2d88990e9221bc1c8835d05e940ae311901b867a097280ac047282920f6739860d0822228c424883d1c76406c189833d2029406e711879f1cce507c714832704ad405612b8e28907b20f419f8e3a907b39cc306841111361fc441e87491146202c80b83931c75392680a8e48a02f16f42df816f031a37b4ae980831c92016480ad4291c594026311950a9ce7010c0208e291c46386e31183492a1538660208e229bdf16ec2df88d98d0e11fa430c069088520f630685bd0b7e5684724942926ca38b237dc08f05cd109e3c581b107710016308891d124621bc45080050821108e0399482874b0f5ca0b439daaaa2f7a137c7e5273d06fe08086e5063e04b49f482f6836f2b9c32d40cf83ee4de2026c049009e013400a80130992105c20d80cf0dc606fc1379007020606dc1898159064a409c2799033038e0e7418786fb074a40b4242857926a62f721d2c04f0092013480384f30dc600bc230963e873b40cc26483a12ad24084242902d0aa219fc26a936d110906de0278049009a401c08186e3083600bc00981b7205a12142a784d511b220849c881c70b2240ca0dbc04f00920134803802f2c9e06da137c0cf0dc608e4309826f064e0e7415c883c873b0e7401783a5019e09bc19381bf0dc60124026801310c2109c40f939108460acc1d084f32865109e30985e6873b00bc1d280cf0c2609bc19381bf0dc60124009842705720e74430c3270c261b8c0e3812f0cef207c2f3c9230e150e761ce842305660e5417b886f123a1c2a213c613064e08e4371883c883b018413a439d89e64182137c3a5019e184c0df86e308361074024804f009a00bc009826f02b20e7415e82b92022402c35182b305621b6c1eb82cf203a40241468c2e84df0124026826f201d0e76213825884df004c0268049037e0e741d280cf0c261b8c20d8417083a00bc00b801500220ffc137934d084f20fc46784d50a9e121480b8551084d09be6f88def0bce181c37d961d04de40222f3c39d0c261b8c1fe8861090a405c33b83130bcd19de31485f51be237bc11c830f061a0e541b38363285e4024805828d075a407431b875d0fa61b7c33b48618c261b8c264854f09aa2364424825906260c8c43087a120210e960678613037e106c20b841d009201340178015002613240848103201a0e7470c883f04b24d3418983232022403c1d284850f42218245dc6710ce61adc3ae4861aad20c3c18485f506c64024146901d0ee219ca1d2c39d0c26096419190110992)))) (q (q (ReplayFast.packedGroup 6 0x1fbc7648de30b7216f42d785bb0b7e3d5c0c7854d1f86114c2478fcf1f5a124c5b38daf1b6236cc2168153044205e42ad805d1a393f0e2dc8b4d04c63fa47bd84fb1f2e182c208889b0fe23d5c764820f03fe16fc7088fc30cb6123c7e780f927aa4fb27e1c29104b63b0a7cece1109d63eb27bdc03d09f63e5a78cc6232a7d3b262de85bf0c5e18b474acef128523eb2730c7dd29092d3613184fd1d223a1c0518b4d1d2a13b4740860d007a104445188131cc2030a74ace9103fe081c0ec8e8f0aa216ec5d18e6183961e7c73d4e178c1e00ec12c4b4d89fa1e7c30f8e7b05760af47388e6904ba1a2430f87c3040e0cec1db95b7056522962a896168e5718941a5936684c71cac73088a504c63a541a78ec9057a1e7c7bd426384c657fc7ce8e61007a1cac7e18fe509ca3f7c0818b4d082222644519375119e208440984d51c2e178c78c888528c12d36395826309ca3f7c08195ff1f3a398401e85d9169a13527e1c4f50e55229639584f5114a3f0c13181ff040e16ec0ec8ba29f8713f439548a58e564eec730872b038e2292799c6151c69098e3958263114b13d47f244f1802a5082131d5ff1f3a398401e82630816228c410872b0b7a16ec2a88fdf080a4f7427886f11e663a5426f8101038e005409783131149098e39585bd0b7616fc7e182631fbe1bc426f80232a171a1c24342639f86098c7ad8fe484c73984aaa8f192bfe3e7401e840b1132228c41088131c2e3a5473095551e320284aff8f9d007a1cac131816f0b7616fc343950b090e030c0098023036a072c0a6834d1ef5385e73080a1047a57fc7ce803d07ee1cac13181c7020604bcad680bd0fda0c4c15c80791d92562470b563b925623fab1ccd9d0972367a5a6c8d51699229618d88a51d9157fe27c872aa05f40bc0405461aaaa3f0a7f6c0610c6a10b27e9c6e30cee4e42395c72b1f3a3f4c73081ff040e16ec22c84f309c613ec7f28fdf1d2a07640e38fed1f8615445f04fed88b216ec2df848908fe17acadf4bf78b7616fc249855117ed3f4e3958f9d1c2e13cc7f28e61041e07fc10384fb1d2a07640e38fd301f203b4566841315953ebe2098afe8e571cac01e8e608e573fb43088411113e243caff86e30e563ebca3087089f5f098c7f695ff0dc618442088899119e1cac08184d3023e132420385b90e5a14142bf8de7024e169c7d794c984421f642e49483a8721d4a7d7c5ab17dd3d6e2458dee9bcf1b8c415c61121151cae7f695ff0dc61844208889f121e1c2cb1c8e951fda57fc37194c90c22104444f88e91132233c43987ef080e0fdc131816f1bce16bc2dd85bf062613dc7f285510aaa3f0caaa8def1e321cac2c481b5042a20ac26980fb0d32520c0a6482b847a054c39684cd02f2208c46d87fb0a26029402e87ec8e571d24131816f0b7216f411087d90a9a1cac7ad93848e5716f413187d90442379c2d785bf09a600240828179104620ac3fd89310ea61cac397842f1f5e50a477a82c704f158e67f695ff0dc618442089633968e227aaffcfed0c22104444f890f0b7a16ec7ef840527ba3cccaff86e50c2258c2a64cfed0c22104444f890f0b7a16eca648fdf080a4f7479986e509ce3a54b18c31f0e15584e46e8836a9933fb430884111132233c37184d502063a54a6484f71fc953261318fed0c22104444f890f0dc6226446784d502063a5407d88e902de5324022870b062605340da8586a99318442088899119e1b8c26a810304c6133c44f88e9121e1844203816f0b7216f42c187032ada52663a4854c9eb701dcab64e6380d21db25d9c92b106d13ae2de85bf1cc5098e1318e60890334945d985811a45098e275826309ca3f7a131c4f509fa3f942408fc30aa2098c10394c90b763a540e3854317c1398e034844f08852c2e0768493161513ae7ad8fe509ee3fb42de85bb1d2a00e4a4c840527ba13a42758f331f3a04047319394a9333fb474a80391fbe040c2798f9d272a228c410812d28c30c4c193941f1d913d6e7ad8039007a526474a4f5b9fda5184131818f1eb551862408fc30b7a16ec74a81c728c23e741ff8cc71d92184c193964f02623f7c40f93dd12463ccca86c6e50e1551860e38937272a3ccc4518b4110423f7c0818128890351847ef84812a1a57fe2738e94890316f42dd85bf090211fc01195cf8bf6137aa86ce610b7a16ec20194611fbe4f7479985bf0d0e122424584871f3a3f94011893709be1bc47f64e639cc6228aa30ce6104c65184a868e94aaab16ec2df951b81621a4c243550d8b7616fc6f7868709123f4c2438f9d013a02c401e8f190816228c409950b017e03b40c68e16aa170aec15c8f7b1c363b22a30c103007237bc244848b1f3a3f940e3812926ef20745a6c89f081513ae2de85bb27ba13ac799831f1d292d2ea308128969312e45b740d1819a03443f64b47921e1c0a131cb4709ee098a5a3ce9504c61e743d08fed1ef60c947f6826309e613847ce8fdf1687010430881030dc62d3259dc45301f12bde0ff820720120762131cf5b04c62bdc8158ec895ef098c3cf8263169206d459d8e95007e4ddc7f28af71bce16e47f68613064e2d2c0988b43103e1f844918b470e5a1c325a4cb3b1d2a4ddc7f285b90b76542c7f6832716962d242c08b10aa171e7c1314b418b7a16ec8304b3b84c61e7c7f68e6126ee) (q (ReplayFast.packedGroup 6 0x50a474144258dca1c0a0abcbf30b023712083cbe70b0236aa082c4e31d1e154410781ff0b763a2c08381571d0613ac6f880f90209055e2dd85bf0926364a083ce8b041e07fc2dd85bf089611647418df101f22c2a006c4fb001904160768af8801b378c5a6826309ce00341fb860d007a04140838fbb1f8e1b8c2088899028223ec11c823f1d723c6479441418b7a16fc317862d1dce50a47d24107807a098c30683f709ce16f42d785bf0146129c6f08fe302ae25140a088991146226c3f7887326ea202c40987f108de11b40e18557020e10947d494291dda18bc02c961904ea55bc32e865b0e5e1ab40a8874d27751096316805b0936109421744a7807a221419cc2550821055e131860d09ce38345b984111f5222649ba846d09263f2a082cde3169a003401e82630c1a0fdc27385b90b5e16ec2df85db020a37847dd8fe3014619ec33e84111132227c48783391c1a06345b98fa902ae017402f848f1f96124c6d88db316ce15642e287fb104605f20abc4e716e63ea43f78fbb01463f8c2f285e30bb61fb4217890502ae118c3fc433989ce0ce40768fca884b1974041874b0e9a5714aac4339828200f430684111146204c0e1889b0fe237842d780bd039606f47ba8e1b1d820a4448f95f10e961d3402b93e08283183402a80e92be2041e1488ec104b63d4a082c5e30bb6378c5a6800d007a098c30685bd0b5e16fc20888991146233c40983391bbe3f1c2848e09084a585c26784d5001600240828107094e1abc0a08ee728521a040e1877701d257c41488eb904b63d2a3bbc8c10945070e01e81c301d602f2340c20f03fe03b424780f908be2bca0a0c89910e600f4147961904ea40bc0698140894f16ec2df9460884b377c01e860d0822226c3f8889910e61fbc2ed85bd0b5e16fc3bb8555084a587c7d294291dce0164147961904ea55bc32e95f10cb61cbc35681510e9a03a407593e0884b1ddc6ef803d0c1a104444c88a30bca0fdc2d784a7107610940508680907716e42de848f1b7510962de85bf099a10940078fa500b250a477346818d5e377c2dc85af091e362c2a08dc50e961d34340890c894f1abc2aa8777007a1834208889f121e228c4098899119e1fbc2f187030e961d3447e890111de22fc41d84a71276142cadb483b83ce033441d85cc927722fc0fa85c5094514265a683391f8e377c6f1800d007a098c3068411113e243c44c88cf0fde17942f185db07ee16bc03b818d27f21ddc2aa8b731f4a522435795b7099a142428580d1091e24ec381874d120207d42e28fb6927716e42d78d8b16da15046e2874d02f620b6416893aab6f178c2ed9636884b133421287ec907700f42c0883aa9132dcc7d2818d00ee377c2dc85af0b7e10a4216850b00ba123c7db8db316ce171468e817696e716f42df8b72a7f300f430684111146204c44c88cf0b7616fcb0b84d51e52002c07d93f928c3123c6d853f9831a01142dc85bb1e960cc42478fb7029a36f40da883b897602f219ccde3169a003401e82630c1a104444c88cf26ea21cc2f185db0f7616e42de81ff040e1f24051867f0aa2229423584cf09aa002407d83391e363cec78c8ecd1076387c022818d27f215343b983311fca053477c81dd051a09dc1d0835d06114fe62298fb309263f5a41dc89b0fe2228c405803d0c1a0a4448f865b205e020c3eb95d68673178c5a68de3001a00f4131860d08222264467855109aa133c0ab800926ea028c235889f121e0ce43fc883b0e05247e30682910cb920ee30684111146202c41d816f031e37f4148808290771d242dc85bd0a9a123c2dc85bb1b7a55b45b547f98b7216ec03b818d0e061d2c2478dbd16d6550c0bd84931046236c28947b38976032ca4443398bc62d346f1800d007a098c30684111132233c2a884d501f64dd4051846b114a227c48787b30e0606342dc85bd0e92153419c84531d6a124c75e47b3969a378c006803d04c618342088899119e229444f890f0b7216f43d9883b0e921fe42a6483b8bc61c0a3d9cb4d1bc600342f1803d04c618342088899119e227c4878703114a1ecc3fcc18f1d523c6478f47b384c61d343a585e30aa2135407d88a506723754a30433983fe081c19c93f91c36077219cc33906863c7a006c4e704c616e42de8f891f463e4c30586e30aa2247c3a48f43031e1534adb963f001a1ecc12d8eb0801b15441fd8885116e1fe446a883b001a1352b1fc5bd0b7e18bc31695ff9dc650a47c155b79f1216ec2df84531f06123c7c684931b611ece2d78dd90cf6098c3a5874d0cfa1ecc48a85db0aa21b8c30580a31c0a0a44a3088d111a61fc445a88e70cb611ac2c184b90d9d518633d85af0cfa240446f8551099e13540ab85132843108422f502f838603ac81780bc923f3e8c2738f930dc6098c30594211e4a518475895b70bb619fc7858703123e1fc432e828d05223b8c7028f4300ce0d8c1678280ab6f1b8c3058885168e22daa30c60b28423c6479254218dc62294467891d0e054fb615c8f0aa77715642ab93e09fcb01140c58fdf80ce025a7e1c5bd0b7e3be4a148fb2924316f42dd89209ef7043c1874de39bc6139c7ed4de3969a098c7f48f7b09f63e5c305841111361fc46f187490a82123c7648fcf0b7216fc32c8d850972362a6f1cb4d1f7e098c7f48f7b09f63e5c30584111132) (ReplayFast.packedGroup 6 0x56242f68fc3063e39242ef81408bc30c6c0a08fb71c91177e7728363061a0074b0e40a58c5a18bc32580a50937003470440a58c5a18bc0528fc31e0a03341898629064e0c7c21281410936004445c449b8eda587477241418b7a16fc78840a58c5a18bc695963f006e375c31585d50bba177c2f085bd0b5e16fc27e849b09ea13942088ec91c0e226408188cf09a613542a8855502825554327817302e2144c470883900aa1fb4052890c8c9f4fe4317862d09ca381c27a8ec90bba3c1427e849b020634acb1f80370baa104444c88cf09aa155426988a3101620843b48dd70c5616e42d781290b024eec3278b78a7f318bc31684e51c0e13d476485dd1e0a13f424d81031a5658fc01b85d50822226446784d50aaa134c451880b10421da46eb862b0b7216bc0b78543025206d49dd864f020d4eee0428083042e015c02a96130a2534ae316862f1c92192c9f08629277618b43178d2b09f23f0a695c0cd0c5a0c94193936908490336316862f0c52192c78280cd2c7e4eec7728edd1bea34ac9f0c4fb17e93b760ca845900923f7a695c62d0c5e34ac7e185d50bba00cc9f084251dba21f29f0c62d0c5e0334b1f84e31c0e18bc3168f05019a58fc31493bb26d234ac7e185d5211613cc76453bb8b7a16fc2258440a6d33da419e8260a11707247e94d2b819a13e4b1f487d8522095a066d369008218b43178f051bae18ac2ea85dd0bbe178431485bd0b5e16fc8458fc30822226445188cf10424eeca14876d16e6014c6fa887d1daa2d041998e0702061354269840f025e1fb40ce81530a2605cc69580cd2c254eee9b480410baa3c14316862f21163f0c208889910de18ac2ee86291dca4e6ca0e8df510fa3c9c3798333061a0074143487d8082104444c88cf10de040420782f502e20d8443e84e511be381c28984d2a7370d741b18f2702020bd2845d3690baa1774020908a9bbb0104208889910de040417a9553081d375e2de85bf1bba50a46eb53698c5a18bc2ea85dd0c9604145fa842509fa010c7e1945b0822193ca77502fab3a095a816cee51f6f019cb0e4f199ed250a476f4f119e4e50a476a4f058c5e18b47244e078b7a16fc77694291f5134ae2dc85bf1a5613d42c08ec89beb16f42df8e07285237d2724c5bd0b7e3d1ca148eda9c1316f42df8e48860b0c141c44df786c60cc41c44de390e620026f0c28d052237d26efc70b00865162212c5bd0b7e109241dcbf5001a20ec72d4dd38b7a16fc4304cf5901622ba18cc3191c8933ce27e8bf5801a388a585c19501212b9e3f793ac90770c642808e448a1305e4253d48107e10416006846f1c4500362dd85bf001a55540c58def0d0e1224243801315ce041425394151d45129e58585bb0b7e1a1c243801b013a004c6f784891eb6098c25385591146204c28495cd017a0aec0da94151075142607394151be6063404844a79d623e5c70d8f650576072cad688131146098c28484a6961737bc2448f5b04c6083c0ff820700ee03e45858813114615647588f971f1a386c0768f6503ba0aec0e58ac8961716ec2df8687090e02747ad8b0b01da3af47e78e1b1ee22f9e15d8b4d8396030a585c5bb0b7e1a1c243809d2b9a02f415d81b5161620ee755883b1d512c2e70d900906863cfa573d4151cd124ee5739404921b3c34a148ed091832b9c208450d804605320c5c03b04c6183c00695550b7616fc6f786870912121c009809d0036062c15c82bd1ce23c2c78884111146204c46081b5017a039c0768df70a1a3bfa460d5551e0a3bfc41dc5bb0b7e1a1c243802300260cfc9b4418b801a37bc244803b04c6183c41d88a30822062c7c6483b8b7600342df8687090e02746f7803b102602fc416c0e721291fe62a18094831716ec00685bf0d0e121c04e8def09123d6c01d82630c1e3a047cb87f91022211c9a68e170cf60a341898e051e863b8c0c5902c8ff300ec06180bf105a1a7c3fc482d8b7216fc25e84bf19dd1fe62dc85bb19ea16046794777857a0c8c70b474b821e0532357c4931fd91a065de80c28cfb18bc02c828f04e919ee307939a8bcb183c9a645598c1a1042286c18b01211426307860d0c163ac41a78fa2820b00bc01e94151d61003600684f7020913ae34482b2894f1044758846f80965052212c62f0c5a0be674f94291d69070e11387e128d60fca082c00d04c63a1c24d80a3020a13cc740860d007a104444c87ef10de4dd47458493085a3fb4236800900a639b42f186790cfe39c4167894105020e541ae82f91cea0d8c73c4155832a1532082c00d1d0604147408621091a112c2de85bf2b6a110a082c2631d0618342df85bd285239b40828b731be20164af880ed1d150416146828f1cd240546f8400d84c616f40ff82070b5e16fc5a6800d1d223a1c6e981d91d360fec051860b020a3a0401e84111132228c44d887326ea202c40987f10936109423785e50cf619f42538e8328522dcc7368df100b2070c14787ed280a020c13b81550e961d344168178894f3a6c7488e810c1600f4208889926ea028c0ff820703b2109423584931d15109624d860b007a104444f890f11321fbc1fd8dd30b7a16bc2dd85510aae3a3c20293dd1cea08fc37284250e961d3447d867b08c6240446f84a70a1a144402f842c894f16e42de85bf1b9616045fa449b8b7a16fc317862d1cda))) (q (ReplayFast.packedGroup 6 0x3aac2f095bc8c5737bc306864b1c76003401c81030822228c410862b1d52189445f8f3f038a04bc189825c917f18941a5825c8c57192c71d800d007218343158dee884b0b3c1d094cf0be60aba0b9cdef0c1a192c212804302e638ec006862b820658943cf8f3e82e71094021860d0c961da427e8bf50822228c4248257064205cc315879f1bfd18ae1898195072505ce21280430c1a033432584fd17ea1044451884904ae0c4c44d87f1101622643f78172884b0334306864b084a38a471d81050c560d140208ded08222264451889b0fde202c3f88172884b37bc066860d0c96003401c81030822228c4108e071d5222fc6fe9589084a0c4cade8f3e917f0294306864b001a00e4208889b0fe2197432d87d71146202c44c88cf26ea1fbc081870100b6587cafb842f2be21aacaa480cb09ea24c47ab88bf110a128a703c0a50c1a192c00680390822226c3f8865b1bea047c2dc81ff040e16fc27a8ebd1d8607640e38b8709722e320b9c0a50cba196c3eb811f0e0216e40ff820700b6574cafb842f02e6552449884f511ea07642e68b8d024e30d26f7c0cd0c1a1394380849b014a192c72a800d0072104444c88a311361fbc40588490fe23d4c3b48e070cba196c3eb8def1d8218ac706805b2ba610bcaac95491c13236c4944def8c96003401c8def04ad381e3b4864b001a18342728df51d820a44706819513ba3dd419082bd1c6937d6312834504b937be189831b121a3cb26ebc333121927761a08392928b3b0c0e48eaa8bc3178475283211e41178618d83171d55126e325849b001a38b224dc9dd1dc6192c24d860d0822227c48789451dda178477884f51df234ac19383251d3e3b6c8158ede9a571b8c38545e193ba251408f857f0a0a251477689dd0c963b8c24d860d082222649ba88cf1146208440985e10b7616fc71681c7025e0c4c30f88851dce55543438ed1090e56b400982b926ce3a7a442c5512c9a22124eec9451dda13e42798ef1023e033477489dd1dce2de62448dee93bb16ec2df84930aa2364caae8db0928b25142718ee2928b192c306849b0822227c48785bd0b7610149ee8ed509ca3be43b6c31f2a1918160b794988bc316f42dd810302023bb48308ed48937010402181051d3d062e11c892727d624d20b8c195071d050631285e0819b03343058fc30c1a13e442640cd819a37d4325849b05f2041401985bd0b7e0504313804f02e23f0c27984e31c0e392430294291de2177c0c5833d26cd18167d693690bbf0c94845417189f205060a08e0709ca177a0a0c84d019a37d4325849b05f204143b68b79028205c46958fc282e313d424d82f9109a0fdc0668df5128a22640528b79028208fc37588fb0cf216fc2de86052852228c4098821119e21bc32581050eda00cc2dd8ef113ba22940b88ee71bae121c093809d1c123ba407680bc96f3126c17c85df06762de2731d5550f86081c2dd85bf07721a1c1878023090d2de624d94a305f1177e3028401109a0fdc0668df5128a227c4878fc30bbe1c2c24d82f90c963b240824605909a0fdc0668df5128a227c487864b09360be4082876d0c0a3f0c5bc8fad09c2381c69581411cc6103c764c3251c9240ac0c54e639dca126c17c816f1c920cbc41e4d2b87ee251444c88cf10de0c7c20781711bad2de67e1811f0b7a16ec2bf8505080a4f742ef963102811816772884d07ee03346fa89451146208444c864b09360be40828033014a18942728e0709ea18147d689dd1c920d149b3801316f205bc1c7836302812de646785bb0b7e08fc37588a511f63e9433c848693bb1db409481c71c1118163b48e4885f316f42df82f88937192c302849a909b16f42df95fe8c0b1db40668df5006a0a4430785bd0b7e2de412b883f108e211443788cf1142243cad18d2b1c9205c4a1486050282375c70389dd1cc621342728fc293bb16f44ee894509c63e0a731d45d0a1d375e37582f509a6556c39995908c0b16fc2de9429019a37d45a083631c0e18141fe89451f0613e47e185df0e151db608181010eda381c37e81409a573b940668df5052200d4307825710821fc442388a12b4605bc05285b90b7a104432e8ee30e92112c2a64b79864e0c847e1879f031524361b1838a831716f42df8f18819b2dcc066818b0f3e3da2212c34b2b11062e5b984250bd238240c585e11d69062e21285f50c96183c0c5876d107300fcb12476d8b7a16ec07d810309be381a327c11f19e5033621285f71f86177c5b980cc8bbf16f42dd86e30dca381c9ee8140819b192c24d8e491dca019c7e1864f1d6a0334437832727360a0430582cf1e1a177c76e8f828bbf00fc11c8e0905721044a768926819b3b943058899019a00fc7248edd0bbd193e21285e90bc3011c12f4425884a17840a045df88223e0a212ce631dca019c10587c905d210941bd8286884b398c772941d299e03342128eb50c563f0c18f862b1f86182c2ef462b868a56222efcee50dca4e6c43a88a11dba518c7c14425819a00fc18d860f058a3b9470482cf1e1a0ae40508259107e216443782a70bc64e6a066c64b0935029632586290c5e18b406680a51bea398c2ef810517ea10943278141063a18aa327c6290c5e18b40528df50bc31784724462b89fa3f0a2f0ce632059177e317862d014a37d406683130c523b942f08425294a) (q (ReplayFast.packedGroup 6 0xabab75c8df11255ba6032816c96bb12e45ae54b5866a5b2a9fcc2212d7223c449587d902a252d49fc9546adcf1af436087c7080a2834a01824306fd5b964fc89f70c0d5b8e133955aad7718dc33853a38266065a64ec225097617325cac7272d750efe1df8b95078632725cbc7cf0f821f343e386b32746091412396da877f0f341df8b9682cf0dec1bc816727955b860d682b0ad135a2441b56dbadb60dfab6fc529088a395ab6ed4650b915b6e10083ba89b7136c2398574adb316a40ef56d788265b3ab6ac243048e0de2b69c7c10f721e8c2d396ceada318dc33756cf8d061a8a7e1c6bf1f85157e2af84a2ad9b0c041db47558eaa223ab64c21f2d915b2e3e087c709b21c5e38b86fead93049c1e68508a7f34fe40624a0d848e101437e860692e725c44b98606940f282c506860693ff27f44ff86068f4f281450386068eab1ccc0ad87c10f8e237443d85112942132417486fe8ea31d543d38750ad8f02a415856c582a64772a10c07728415b06b60854cad87138c29256c189ae395a2ccc599292d4e0e9c1874ead7b0e8415756b98fb21732b27c16b06fd56762e0959ca7f3593cb3041cf839e172a9f5c7d919194f769ee93eb2d7a48b28efd3f92442451418f91dead03195cb5c4cf580b656a467a808082b30564b4056bf80d212c2b5ec31f064e47929b4c22b26d14e769ce817cad7716ac3d156b989720884a4e56b789925ad608f8504ad670bec1d256b185f60e94100837ead5f05441af56ad879659a2b55c22129695aa63ee85cca7d74f748a55143a7d6450a412c215104a05e2b53d42908bd5a9625c9668a96b52d4aa9490980b62424afa56a3821605b2a4ec7dd2939347668e8178894f087c09383cd094e05eab50c11704215a7e3f091dcad3b135c2a65085a10a4134844818b20255a6e2738524ad3300d433d805b27515a5e439841cad2b05ac1be56938086095ab48d525107d107631a841cad1f00ecb4795cc818300ec060968f90864d32b46c4b918a107963b8867482b309240ac901f063641920bfc3a106ad05ee0bf81e502f55a2e1938ef2ad1321ec1af54eb8a9a138429252198fb6477610f94eaa28748648a1831f23b95a1e0328524ad0b01cc9e556838682200e3b48392810b200c042566b80de59aa425c62f0cfa212c32d568182b240d2ac1c7db043e560ab3fc21f2cfb0fc4b3dd6110ea5351e0a981511a8d59e6038851d088d59de1d1830eaceb3224a5c8c58ac9f00ccb27567390020202b38c0130036025ab37c06700ca0dfab36c7d90442173242dc85b04e922b642888ad275959ae1b48286acd3089ca5c566790f6556ab29c0132ca5560eaa9958307e15996068891cacc70e9c1595661a8ce1732b2fc10b029952e63f094b892132424040565d9dce329ab2dc11509bd59660a1835aa907520c2e640c58e5e1d4a060c0c500020302b22c45500d25912a1cd4390b99595e04e80beacab333c25c8ccc922724ac48956538036024ab28c0372c9f016433e8de39bc60202b26c22b03ad592e02096498dca4f02b1fc15329ed58de0348444ac631b9408082f6ac5f06dc2085625ac0a1042b0ec1011dd1586600d82b0a71f0fdc9c7556184465582a8cc2212a310c0e1238302860f18041834be781422f9a767c03f1d9d206625e8818a6d7561c9b554898c6e52229cdc1172735262e10d898a90fb183c43e54638c1a518a137c3e704dd384e1a38e12ac2f00e4b175613807a1042770c3e51dc1582630a95b6869f0d0c1a7508b8e8a422aaffc3cf297519ee01a867aa9f70a3cb0c4e2f808638ba2cbc59729f524d611e8934924f08e449355c5808e21c2ae0c11f020956f606d93daa6bf16ec9af4ef589363bd2adbc043082156b60d283baab47183449c559d98d212ec6374a35845628d2acbc06908a6504aac8c6370c721f4a846c63d2119562630d95c086bf1cbc1af554f9b462be425d8d92aa47069c2bc54ef80e2110aa76c20103f20762a4cc68b090d522634186170c0d51ae31f8444a8c301b4108545d8456035c108545b8c5e09d29fcd3f906360c9c96453f9a3520c748b853eba7d60c7418d919ea7d745bc19392c4a7bb4f74967832722e54f7618e831b23614eee27f828d1eb10d3e1a793e30c3a565a9cdc207040a4e26a87830ea6d316fc06d8210a6bb087c0bc53518486100432393cea1171394aa7498b8b0217224c4c9891316181a816c551114a161c47388d29f871aec3034fb78ba607dc0fd857b0f82214a7d2c7e126b915ae057856b09093c6e11789472ac616ec9a84f1984564f7a788c7d92a913c3601f83271fa53c167e395551e353ba637282f49dcf1f6411095232ab13b96193831f1d493b4620980969d9316f42dd85811b713aae2de8bea9c6b040cb044e078972335a378c10302023cb2315c5bd0b761bc426f41738c9633cc27c81730c563ac430784e51f26040c01f8e452c4a37be3cf8f649baf00fc9c482568c5713e40b98df51e85103e9f8812e82e737bc306849b0c9605cc315876909fa2fd402081030822228c4108dd7068213d4703839302de06542078129294638b4148831b1bf138b671481c71d85381e1a0890c9baf192c31584fd17ea01043068411114620846f781030ed2101c24d8dd71c0e09242f0812f09ea38b471f81c71eed38b6b1283189c0f040c0208df51c52) (ReplayFast.packedGroup 6 0x2e1c11084b91cc127fe867828b21b9201e17088070d821b0ca0a8cc70c460044822905508bd201e91c880701ce0b8416286c10d86036416980f9042608cc4ff87a12e8927fe18987c10f721e8c1de854127ca40f45e489ff204a47dc85f91b70cfa00c402c8de2a24b1854309929d057244924ffc9ff1ff20ae482449ff93fe483c86b82b92461201e4038623067a5b4a403c541100d42168018ff120fb0aec810507980c24fca801cff3057240da7f9cff3051a400a7e9d0cf051e42ea661d229051e470a5e4cc0b182e304460a84b9297127fe3078613226e0ae4953424d849a487a3d3c9ff141212e43d3424d849a483c14882b921b9201e1708bc92472033cb9780e70f821f1c06c82d301f25c0c119822b045e0e441bf824706620cb417e8806979310041ff85ef2da2117a403c7c10f721e8c2bf93450d860b1434183132806522430486a10c42117cb87852909c211fcaf78053100e2f248428ff1206a409c8039031038a3f4a5e4cbc920fa41e2403d55719865c244035557aaae2f2681f903b2dfa0f3c1e081c31791330e81f903b2dfa070c6615557a0fa5d9a842cef3210942868508390a96b1844916527386b642861b183588e2f1c5c85052598f9e1f043e687c7005a52d4a01503da4b2409481e9072a4b349648db828f23ed4966148828b249d4286a0182e0a11319049e541d1adfa50ac0e89754a10f190416b93caa08b1504337503d851a40e2382d2590e0a40a48038d5120691c1681e860f0e0940f685090871247010c9e0470592461c148449045008618bc14693869247247449188731142582481e828d28b54966939955724b218343059214aaaf48b490993b1806e4f0292cd3b10e0a485492c91c4a76324744918873114219f449c91baa4e749cc30786130c2a4cc2939c0352752483c14892732782498a92cc28f2ca12c6e1c88b1aa41f0a2c9d85081979635da83ed75d0386313a82ac5292bdd330e6618ba4a06f41541469036900f0204af88807242a483c4878d2aa07741f48409027051a40ea83ed07d240e0a3c8dc507d85160a4492c425584aa11b283cd76721064204813907d20f240ec82589170c5e08e41fe86e30cfe555abb3d767237256ec8fd576784ae4ea44238059114210449294b6196c23e945aa4b159cc22c546b557659b5259a46b65493a07e5d9258ac7df162a524cba55765989a3194a798b82aec718dc30b8670aec31384bafc3911cae1532baecc57171a0f0c62446d18fba1b42badcd6d1f4a36a2baccc8928563162babd24b23e20a2c837573fa5fa492c147906ea37f0e44196964ea07f46fc81f4755950235ac6d48d3d1b3a500c3aa974eae3b31346328c5f2d4a318a935cd6b1b5636a49358be2a9bb319c6268c6518be318c3ed82272e7d49ae10c86572e6548e616b82e0a43f487c14782912365487e8e9828b247146fe90f828f052246fa90fd21f051649aa9d8c059275300d49d48256810b24e401b8084a4d3091cb8e4d5180824f026a4c6152d1d333e935849324d12f0e5e18bd696375a841ab482f905e2f3c66483c91a912c4e58d8b12978735441e48cce905f20bc1e783c3197920be5cd83c117850746a6e81d10f4a1f7c41793b11ac55c0e1eb83b8ad875b0c2a64d459a8a2dbaa42c7dd04425212589cb132e0532fe1e183cf197d5d565f78bc52eaa2e726a5c3c91a953316396967c979733145d383c117955d561e0942aaea7089c10f8b60962b087c10c8b14ae8335acba08d6ca96b045437f47158e2a1534a5a96d2aea3183cb474a7d8b0229f2558c9bf0b022ac2b21c0390572590a38bc7c10f8e1c5aba7c7df07e555fe30a957eae9b12e46c2574b8fbe1b3aba4c7272e8f1e8cba2c4f706b52e561ed87c10f722e52ba1c37902d952dea5b93f4ae8312e46b3573f89725212489c9130d995cf63d1834703bd5cee6618bc907822e92b9cc7df0d995cde3dc87c72ba95cd623984b0ae671f7c3669491296533161e783c319895cc614d927e99870f3c1e18cc2ad1f0ae4b474d939b2612e46d256e1a87a5b84a0b572f83f2082407c4b31879e0f0c598548b8f72522a58dcb13043e086458d56a1ad420c426cccd991b5550e63ec94391e215cb6100820901660572b95d3af1cad5ca60308276ae4f05240ef5611ac225522b92c32123515c8e3e087b90b3a51e2b90d17725520c6c8f4571f844e1732b8ed6a10059520e3ec872d2905506609d94189def07dc2e940839dee020ab8dc2fd0dfd5c660ee84f703ad2dde5bb80bcacef4bfc8bf832525ad2d765ae8b609abf1f3c3e687c706fe0844b5096769a8b35dc5f88d5f1a8a0f0c0a89218ae2f1c5417e8352ad431f3c3e681132d415c1e0569706ae2b0bac6a15713a43250ac4c757118fb60fc26b9c5811ae55c3e3e087b90b2251e2af7c63f089115f6af7857cae1b1bcc186570b81b612c26bfc7d90fb635fab3ec7db2cf901d606b8074a75700d49d5567f8fb659fab84c0352752094a589c2270436088458957078d1a0ad2b82c63f088134ee0a981511a755c0e5ac821517ad5c060a996c8adff1f6c3ef8dacadfb35dc6ba84b91ae15676ace8ad6adf7045c1d18308adf31a3415856f7815a08429d1c15d274600b2b7ac2fb074a08041bd569bad361532b79ca0d0a0916962d29576ade3053c1bf56ef8b0206749c656ed8d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x422228cc3d7049a06540d19671067e0cb41ed87a10f8e1b04361963717fe53c43508de317f60e0c24794990a32141426e96e9179114668198519179140ce3e087c70a4a08042bc4de38d821b0cb1b81950f821f343dc936b2cd60e0cbaf854d2d965b9a5ffc7a10f7252345ff4d638b063006473889c97ff068c12686c307b60ef40ca80770f8e48e45fd83830a562c565898b151b162d746b28d3b2d3d2fee8df854c979303643e787cd01ee045410880af0ade06ca5bbc2b9252125f630a95d08347522c0d145cba1760aec8d94273857a0adc8f2828d21d9074691682b7057a43920d1c727049a405407b80f508a60234044845d08b2065403b80e705c248e4b6986c304e61e842e5833103a216b4b2696cf034617bc93441d18f42172c0e886d18a820e420e8cb1305d215fc18987cf0f9a1a943e383832d620d9410881992066169c27086092e1e25f40e890811ac62f0c3688657179907460e8803d0822227c4878b771a564c8492b828d24052dde993925b051a48220e8c1d1222925f685a8d630bcf494c8fd828d2625172e27b835884e71504a4987c10f721e8c19f832d07ae0ef436182c506261a941c8835d0a0a10142e585e704e62ddc328c97d216a2f240e38bff180212e45fd45e78ca2179c908902322b646bc14691488bcf322c0e18c5a8b970d743e087b90f460ef436182c50d4a172c13985e716ef2ddc01e840b114620844098de321a245748a6828d236143460e3812f001602f26f1c89f121e2264439861121a21c2c00380a10bba1b9413c922e96ef43548a845e792fa2f240e385e716ee4cc41469264979345048ab828d2335179e0e38b770c26179a5bbc0392396476c8dd920b047a028408083f900c22dda2f3c03904722f24146932b25364b041fc806101421b9408087f70bcd2f2691a926305725d6a139cb131792378c86d8273007a02dc0e3840b113221cc868919f083a4572868c61121ed09ce86a90df2172434487f804104e5435630890d50811436e86d81c72282458c892968ea1b7436c86190af21ea00fc139c10104e5454686f90d1051a44da87bc89f121e228c409889910e6435401e80bd0e16071c2ee86e522a243ec8b750d59132227c439890f0e16177437290f721aa43ee030827896932db45a48b66a16b483492f828d265925f686d90c3051a448a2e5c7c706fe053c58987c10f721e8c1de86c3058a1a9485a86a10ca2172cb898a6114da25f45349681139d172e36182c50d4a4964a01809d0dc2172a328d343245644d495291e32ea1172e2e592110c2243ec20445cbaeb2172c32890fb0e16102448e93292d2e498285ac7c706fe1a94b67970f0c1217c40af809d2422478c87d8411008200f485a51e3a68648ac1469270a1f7227c487889910b21c2c2f186e521f649e48f182b9054d48469309211051a4cba811c611008251643864d63adfa070c5f783c32046358abadc657174d0016002870aaeab5c24382418b8572062a126c6d5049953ce10c94f2aea70cbc1bf526f84664f7a811d0350cae3582623c19d0336311a661d02319860a44145926e96c32d84bad97551ad65d4ca79575584425d12320c641050540d681a974eae9b490c833828b23d15d163ee947ba8f61b3aa79d4f32e9d5cf617d943cae7713cc3d1570fae121c14bae8e6103863162b84d67518e1381e66f8e0719b94ea6307805b27515b4e16982e0ad1b5bf4b998ceaaceb31bc25c8c68ab1b054c28754dda0ce490c14792dca9270f6c3e087b92e7949ae62f8c63097231925e1d73b178543765c78c17879e305a81ad4912e710936126823305c2036407c4c1598ae2e341e78c14a00f08bc07c4807989a30341e78b828e2b53cca59424d900e48e412697632e6e401c35086830d4a0b8436086c301b203e41178715207a537238ac24128921c543035007aec65b3c311903d18b9093680386a1049a40ce39396d2a00f48e440397630f821a94b67862305c21b0c06c82d3019e03e4b818233045620bcb464755981659a460a4705a06a59d2126c807065a5c24350831324720ef43d083db0f3e0cf419f94f105c21b0c16980d9058a5d8c07387c72e3a401cba0972f01f21c141bf8213045e0ffc1f6839116ba223c413824d02fa14ac69d424d8d865d041f6888f104e1a941268fd30a561d5469d839d26ba071c661424d85220934b998cdea00f400c1c38b131629400ebb286a524d65634b34821b179d1c16b8e80e70d4a1f1cb9780f929260dfc109822f2e820e441f68749111e209c5ae87052046401c0bd90031fe6071c5cd4705a1ba01ec2ec870496bb2d745b15007a00e40cab84c8072ec60ef41ed82e101b21b0c19e92390d4a03e4119968da92659466c5974d1b192c563528b152ec956363528e6124d5555e7308d6aa9e75244ba553f3814e563294ecbcb19a148b68e582bb2185479615e82b721a5172e2e5975d2e66315a2e5c7dd0d9a246448d88f5112a172cba7968ca13b0adc7fa5043a89e588a81ad0351cc22e3281ace6129e6315a811d04320660a3484e5007a06a40a47f89007126e408a8e1c7cf0f8215d44a39622a1bb43748e189ff253a48b4909914b126e479294ed20f049a3bcc93151c3851e0a448e29139217646ec49b91b4a1bb330c907829124dd201e3938806a0ab2e9c822c4b9173d378e5868b8d171e) (q (ReplayFast.packedGroup 6 0x159e2d985af0b6a16c46c48d8b1b0e159c2e785310a2e4e4c33654d18082102ca3994aea96f16cc2d888d511d252bc7f084e91fce52ce0e38584a95f16cc2da810309a123962db85b30b62188420f8e65091a12247f38fc5038e028c2c2846b26ea2392088c1110059524e3f795a8885710aca494ecb8b6e16c4a59442ba95e3b2c2158e1d0b6e16c4b04889b118a5266a4c84c288570114a578ecb0b6e16c4b04889911361fbc46284c301ce063404885b70b6a014c034842b1f6152ceb04889d09854cd62db85b1266952bea5790151c3952be02585b70b62526426188c51136568c4388feaa93303b4732549389f63e82a45c0310101144eb5495270a25504635b94112a6d03f607f80fd02025a22a40caf31b1612ec6c25477ab8e214aa35c3e90e761f4aa2cc0b12c414e9e03993a6a8471ce43b953bb8fd61adc2e981fb09694e9e32384448df30ea4a9946f58df21bd43e953738e7a1f4c37c8524a66b582444e84c0a65f0cf404d532d96b62bcc03e8c5ca657131c44ec8c711391bbe37786ed0fa53ba611188d78fb658441f944db8f06136a269c6e502123ba446b84d2a6531e041dd532184460f041f8526581a651da364c7e1044e0fcc447892b0e5a1d4c44988f50b9a054c932872d0fc2089c2d883df09721b240e183f3111e222c41388dd11fa4d74ab995590dd2154c081805b274d4c0e447889311ba23d4ab98c9d2bea4dcc48247358e6e1cd4303470f8fd2514439a870f0ee54b0635584bd0d9d49c61119270a54b1cb43a95279870a5352938d4af01e549a603e9265aa9a52049fa5263a9025d3a92cc7dd24b149862189540a4b3089425f85cc8abb1ac41f285b3111e224c44588dd1dc223f42ae8510a4ab571407c4b3b8d3e036cade8f1900d22cec35b88530d2a4d4ca09923984565934916c7a103b148ae0128484a42308ac07c520d87d20e44905d3bb1d4d478e12582c2967756f406d822b167514862908071088d476e9ca91c39802161a33bc61111da1b9433b4145828a077a8ddc4412e0a46ce32187d28cdb5644336516f84860b6a8add50306fd01b60368442a2af4cd49a18551268144960b08196a09f108c16d49f9827a076a4fbc9f713f200b2801c4bd2b013c3615982da859759ec1f941ed8e361dca0f3c227296d078e1e0829b0fbe1ab40f182cb03ce07b4a9c41e390d621a4441888b073e078ca594e9da09e218a098c17304c504ae3ef94db07dd000e0988003025535fe36d81e48ebb185c2f986850eba19ba6bbce9d04a5351e3098f0c9a8b1e04b814bc98fae35fa252c6b1094921f601a887c8b331dfc2cc4b958e8a5a5258dc6472d0929c61ec94d0917716fc45d436f87d60dba392c0692d0d1bf6393835a8c6f1b0c35b82e0834718dc0d1824d8da65d8a0d1c24d202a1a0c31b81a30f9e1f043e687b90f8e5cdc37e822f030a022c0c68087138603d436a82e12da6421ca4682110d8653543928a710d46123c27c835b06ae2e5427183bd07ae15d4b5086e12e3a45048018d9915ce4a2c88791f723064c0cb2192f695cf195c55ecda91b4a16045f24a71880602bc9348a478e4e0d5a392c5ed0e4a0d6c1ab83d72d411bf60d197370c6e09343e386fd0c420124adf809729e2138c03480650a4a153237ec24d0c6e068cb9b90150f7203d407b86d524720b8436086c32c6e508c37e49c38f42265e3ce835a8dfb1f1c393854d224a5a541eb87a10dfa504c032969a8dfb0d5c28286fd1635264e97e924b051a47c23d3c89925062b9c91846518fb2172231bc6d5049a068c32887270c6d194622e97368c6f194431b93e48ca314ec3284705a2124a1c15c91f08ca3093480a81a3224a068c17086c12da648e412680f701ea116480a86830112023c1de83d70f420f6c29486510d42123c38291572de60d5a382c403011e2c4c36186c1202a1a0c046808900ee1f3c3e087cd0d4a1f1c108837d179202bc93492590dfe1c144c992fd221e4a2c8fb82b90f4d264e4c98d451aee2af44e194f314e1264e4c98657132e054452349939a8e264a6bbcd45157a265c53886cb23b9351632b8a6d2432264a382c70513c6278425c89d88ca309340d1808f0112405407a80f724720b8436187a10a520f6c1eb83bd2da6116403b83130d4a5b3c30485ed1a8a053c8ab8b132eaa35dc3289140a2af1f3c3e687c7066e042cba14d77a5fa443c94591f705725a32328cd770ca2102444f890f0e1a4546928828d23f135de32b8d769a8b068c589824d00ee1a943e3837d16365d5427391c32282055c6a2915125fa5cccb7e415782ae37028a8c6571a8945069269305051a47d2892c7c10f725d1a87bc015003a025a0d1c6d5034543966718ce9097233aa86fd0df170935de6e38d7724322dba86fcc430786313a86dcccb197f32fc5ce50d5802e007c04b50bb89722a1285ac06928d50016308800496c3481c88d82b9252d2c56a04848e83471c9c0d147178a560e420d1c1a305c109ce13991cd0576432228cd255162a48020d1c5192e461f043dc85190f46169c126819503461b0c3e087b90a321e8c360963700ee2e542bf9761070614ac38b4b15851a4c6a38bc6a516c25d0458a8cd5079e2f7228cc24d032a068c196851907fe1884024809709c6007c38b45198a320b82819c17d1bc752041f64bff8c7e12a4b1b4bfb80ce) (ReplayFast.packedGroup 6 0x36742d885b5116600040f5c5411ba216d42d88d7d0f5e07ac3d582ca916700043d781eb0f5616d429d8d690a7a0b2c6d048a7914e11cc2da88b30b6e16c46e5853b0b6e16d445988a708e63642459c529114e149c2d884730b6e3652453ce150a4e12a23d8c6112c2512a670a852909511dde06d84b48b3318447d845658b6616d46cd44a98b6616c46d144718f8e12a4292442b859e2c6a000c00108e21594247842b0b32390c7c385cf116e235473284e11f21166600084710aca123c215860b081222644678e650f620ce44534565800210ac30585b30b62122c2b284091132227c3f788e91bd616642c18faa8b3310ac30584091132233c732889b118a122c2cc8de50eee22cc7ec45998b6210ac3058409113e23a42d985828acb10ac0008471091616cc2d88e431f2a15947c088cd1c06166446188c9119e23a473285851c8e3e422b2c5b30b621592466c48b1f2a376c2d985b111663e4473288d311ce16140e38e98916701a422985b30b5e16d42d88515116621842fa84730956373c26f81150a7e005447244718002123424484708eef39642cc8e0e88e311c421545998b6e16c43bb44718b6616c427d84e308e2234c7328e531fb23ee474685cf038e22dc474858488e316dc2d985b50b6222d42cc8e4b08d611c404e8e312a6e13ac25994bd1b9a149c6e4459991ce22d42d985b10b9e3ef4a598e84800300042cc48cb8d0e181a40bc8c71151000600085b50b62205c20f853b0a5236ea40bc5b1102e105c2938d8a8eef03b426145998b321dda19cc03d0672173a453c4e11f711b3636a87d28b33000421585b70b6a16c445388cb0986130407386c70d465b3c33c86870b321b3405c93ff17d233f45f545998b6616c4a5585991b791b3630585b70b66392c23493750d99232e3058eea9167114c76c47779c86000446588c311921fbc9ba88e91bd63e0420087771d5e405470180ed0482376c2d785b5114e173c7c386870d4623347b182bb1e1251649bd88b328220b7458048cd8b6616c446847779196232447488cd109210ac2d985b10eee3d8c468c7a10b063e52465c8d101da380c80a88cb1d5d23462db85b10985232e00085b70b62229c15c8f092c561b1c26044718b6e16cc053867f08e122ce35186b70fca1dfc3e9873d2c4d011e0ca80468003188400045d1918a22ca077c069089e025a000c0ef000210ac72187a11ec6188c75786171f36376c2f485b70b6616bc2d88777107e211c3f79375119637ac2e784c31f023e1c076848b1c06114c6c28d8b1b1259e425585d1195d229e2da85b119ca33542978ce8899f10c4ade40ef800203bc30b8f9a81df00042158f950b6e16cc2da85b101de3e4437184cf11a2234c45388c511ce37ac26185851f02390c07681c71d32380a077cf9501de389c72f8deb1f0214544768e149cbf390c2d985b1115623a42c28e47838e139c73f4e278b6616c440b85151f0215966f588ab11d2160a077cf871c86123c2e78817116614544538deb1f01000621580ef0aca0002476c47311d918266f587ef271d000630485b70b6616c4204889911361fbc9ba88c51bd6130471384610b9e11ac2348001013a029c2f18e5f1c8e18247d88e530bd6139c28a8e15297a0acc737832712fa195c9e04e158b6616d42d88e149cbf16dc3048623081222643f78deb0bd616cc2da8eb31d7e3a8428a82b3056252f42598dc89c4f188c7138e931d65389e30486231cbe3adc7138ebf00863ec47294ebf9d7e3994a3984089d8f0c9c43e4eb79d6e3a4e7658fe12669397e304803d1f62104444f88e91cbe389c28a848f102d397e2d985b10b063f62713c5b30b6a16c428a881711da11cc70acd9b0a76373a476c5b70b6a16c46c8853b1b95205e2da85b11b0e14ec6dd4565885618242b28817007a3ec447648178aca205a476c62309c23afa40bc6231c4d1596077842b0aca18240218fb10f63138472945658c12010c7d884111132228c3f79375109237ac3bb85cf0aca1e847b5456589161e842db85b30b6a3dcc7b385651b1236c42188db88b9f16dc2d985ce81df03bc30b86091c2a3e840768e5e81df03bc21546cd913210220f9c2c505c503be7638ecb266a185c76396091132228c424882126ea01dc0778e930c12010c7d884e71fb903be3d885b70b6607ac0f987ab124e1b3448c881701de4d5c15c80b5057a23b478b846b1ef23cc41d094091f813b1e30b86231d8d3ec620894731cc93e862db85b109863bae44e84089d33565c73f4047808e025a732c6e30b6616d42674e1d80ce4232472c2330125159e31084592b7d10ae2b38fa108563a6447288c9296e3992472c8e51c3a16dc2d894989bd716dc2da8eea91cb159c7d0804908563a6422c88e48acf159c2158e99008216dc2da85b11bd610442ea860d1fd6114422e8fb11c3a10a473288a901da231c2614deb8b6e16c46f54fe18d8e3f1607382e68acf16c42db842b1d3201042b38609082237ae44d88c50986039ca3784c08acf10ac74c80410b6616c42b38fe70816227c4748585038e39922b3c56711324dd42d985b11bd636242c68d8a9bd716dc2d9848b1f8a39942e7c0a308d5159e2158e9929a23f840208deb0b6e16cc2da85b10822175c2ea860d1fd6159c2458fc51cca11a445988a7118a10a42618fb101da18ec28a8ed31c39))) (q (ReplayFast.packedGroup 6 0x2b2c7b0833f068239f47108f9f007e3e14493883f04da279c13389c884db13fc11d83eb0fda09c41368c02959730741a74ac5958a39f41988f40958b0fa41898253180e07f475684ff07d62b12129c1fd1d5a13fc1f58253158b0a3417086db1f31094e1f483e702363e3c1fe81fd1d5a13fc7be803b1f0a040c11d83eb04a620fc3f6827118050d3e1a784ff07ce0fac1068c9304ce30221a7c3e707d232c4106c1fd1d5a56c4afd41fd9e822b14791834f1cfa2b2c19e8f61041a07f41028e4103ae07145bc8c1d872e2efead88f0696f313fc1f383e916fe099c5df4acb87d60b7c9d993d0958b566c7a0420d9e820834acd8f22841b2b1427f83e7041a07f41f58b791596307a5bccb791e8213fc10681fd07d60bac16f92551f320a3c6108c1b18060cf41e08f6096f313fc10681fd07d20fac60e8acb851e0b7c92a8f98958b405470040c38072071406149618c5e196a472c765293513b610f822315890fee447892b11ba209c11388c30fb255cc0a992a51e2249a4aa6860b00b64c0a05bc3fb1d8602dc80a8e10816f0fec7618cc71f9e396c07681ff00ee083c07c820707f63b0c5bc95c103b2041401984ed11ca098c2de85bf1f2e0fdc30695a32be22264451828f10263bc467e942908be258456580b70fd92de67e783fb1d8618745bc8f971cb600f46e68e1101da37244518821102633f4438825d00960c4c74888e5195e02dc0974dcd87f657147614dc996f23e5c72d8da3807a102a6d0d01501f108f611e80a10fd932be18983f707f63b0c4728caf1fd24e544518821025e07147bb833d1ead32be472831307f63b0c19d834b1e5e3ddc11f81c5025e206c3f684ed2b8a38425bcc3fb198e3b0a3fbc23b20f1140e2498c5e87f71fdc1fd8e110a0632bc22e8b7899fb02fcae680a31e2a55547df4b799cb600ec3fb8503195e2de47cb83fb1c2216fcb228fad0c2a3e5c72d85bb0b7e3f3c6d084111146542c67e88132cad2de62df83fb1c221fdc2818caf2c8a3eb422d8b791f9e36867df85bf0926335a67ec5b90b7e039c36d8d9691db12fc63c45038a063e5c476861309f23fa2476ce5b0a063e5c67e84f911da3fa267ec4fb1d2123b647687f700764d34422890f064e1c2a281ce5b00761fdc30a957c87f7396c1fd8fe90a063efc67e8b791f2d33f6aaa8f150142184c01d87f71b412aa661c89388a070fec7f486131cb600ec3fb85bd0b7e028c2818caf05163bc4a14863d1f5a2aa46d08f96955301dc72d820f03fe16fc30d8aa90fe63f3c07c84931f5d1fce36d86708a0713b401d87f7269a211c4048aa901010fee1fd84ed8b7a16fc02c805b1d290fee72d83fb1f7e555478a80a11b463e5c2768fdb07fa140a1fdce5b07f6028c6d18f970a071fcc47285028fe700ec3fb82390fe6203c67e4da380761fdc30a8da19272228c4098cfd817e2aa60768fce8fef396c3fb82bd0f3e3dda281c5031d211fde3fb8f150572396a12ac2552c111fde7f488ed0c2655547df8cfd15520c9c72d80a30fee3e5c3fa96128fef1a24193803f11ca55547df83fb11da184c11c820b0b7a1f242df8da3107e095c6e48ef12852250416796291f5a0e846d0801b10ea0a043fb837b00b63b747084dc9851a0a2c1318e111eae116c6bf4da3aaaa3efc1fd886f0fda36844a08ef100c201647ce4da1872a0e8417b8f2e9b3b584c6cdd4571a552aa674886891552098c30b86db0d4655546bec4fb091d35a609e80969a6b184c8178d2a9a5b016414595f09553192c5544cfd9eee0af472d48e5820604044724caf84c60a441468f571c2204c424d8fe915520c9c7798edd1f2d2aa60068e5a91db1b9437188e59e5e2d047ed48cb8dc6135242dc8cb0bae175442d82a691974d34465883f0bb6216415348cd8c1e0a4433d95072c01232eb48934c91932cb45c78127186d230e92c93bf2e9d1c4662787e10fb631bc29e8c728adb1c7c388860688e30fac36087d2800311c400085b70b6a149c29d8d90895b18ec22041af8b1a4dfa0d5c1af035511c62d880010b6e36542d880010b6e16d42948dca85970cec1db400180021e5446488c3059616cc2d88da30a52232a165c8cb08e2135c16544719196230c2388203095a53642b644718efe232c2d784d70af2080410284710fa6146c25a48cb918600042d985b50b62373c5558aa911961c4c3bf87231f8634bc23d8607119a16c42da88c3000216cc6e788cb11a31dfc10184e50af1233625a84331b39232e46185b10b6a16cc2c88dce9187230c464c4f50001230e2938e150ba607dc00084e526fd1e0e0d8878b076d15b610682090b5e1f4c2b68401087610c400085b11502187c3c1456d8a4a15b425748b38d7e10ec25a48a78806187c46541ab835600b22c5d22b0c0d15963438484895312bc25887c704121492165c5750aee1f0469641eb83625392000c565059616dc2da85b1095200046e584d70b2258b2000c565000216d42d888a703d6162a453c52d0a560b2c2b2852909525a744538853040616442bb48a789521594b4e82cb0f8216442ba44a98aca12a22c5c5b50b6236742b2c53b0a4e229c2c58564914f149c2d985b51b360b2c4538d351f6d229e29385b70b6a36423c1c7830f0e181a3d7c6b710a50b2e16585270596229c2d885291b151eae30983231a550b2e2d885b51166) (q (ReplayFast.packedGroup 6 0x1f640a983f5023e59844a48955097e26c434f89c0929308843ec815328ce262a1fac2210fb21c9c0a985b507fe1014282857f0b4e194447888dd2ae6267c1fa89490802100c063849909622a2a4cfc8f110f623bc4aa897f13421fec06580c9136a12dc4cf49a18332067c4d383a52d660ba4b5789a292ff0f7c1f280f3133d0fd611083ff0e4e1014282857f0ca223c446e9559099a132c3ec815307ea2526b7783df13090fd611083ff0e4e1014282857f0ca223c446e957312fe2524092c05d0442054c39683f51e4650e4a4181250c16256cb32870a92ff088432888f111ba55cc02e80cb2872520c4adc60b2bd624124a6c15312ee1d3c6ed8a0f13422534514895b1e2a28b43ec8a6f2ddd25363a78977003200ac0a689a10e5a054c10a89bd1e2a28b477387d9129a283c1fa8ec3144e3c8c4bf94392906049409085910dc6182c514870b2cca5bba4decf170802100c518895b2e16289c25c8a2292ef1d3c4af8977137a52ac5168d3112b628c625f8a2394461a7c5184d318802100cb858a5f144526f64af85ab12fe52ac516497f82a60ffc20287d9044250e4b3087012d69257e2d583ff080a1c9c4bf474f937a257c3a7802b0042009c00c8982937b1d3c0158021004e006476c474f82a61cb44c287db043e5c044de8d31104e24ac0bc83250e9d26f610f87db07fe10141f88509111e224c08f892b11ea1d3c38085050afe16ac2ce944513793cbeaa4938106bd3c8e1ff84050fb208849c181790e02209c28288f10afe194278bca2d1e2b14ec5104f1182a64d72784c54315113c1e2a18a8294d70f7c1f28a6a92d303244b44ef18afe1724478892b2ad61d4a649c6ab19253bae200840309725c2c53c427f8dd609fa76cc5a713053b2e8fc928d05724442507c3df07ca03cc5074ec5840e1f4a712c0430c2a38944524ebf8c2a5a4a715c73b06f1217643989aa84ff04241cb82f710ba09fa3fac7f5081134a60d283b294df032c5378a27096e283a537c0c901a6256c7618a2694d703cc5084a63843e1f6c69449d18aa238aa4d5c6352e5126164e88a6b14de00ac010802700323b0c53189851d8a297c4d5821b1d7d297e52f802707fe16b43134ec580420064015802714de3b0c4c28a5f07fe15fc3134a5f8b2a297a761c40108065c2a6edc59114bd29be07982e50042006401580270d3e2612533c40108063ab2079c0f314de376c5338a5f0b2a3b126edcddb13563b0c5358581043612dc53180f31d7e3b14537c2dd14dd3b162f785fd2bc13afe34f8ebf14dd3b0ea9580f29bb703cc16e85ef0bfa0ffc20186a30b5a123a6e8cddb1ba1292e1b5828683d7100c2028a4b03d629fa4ffcfd3052227fa75fc6ab1d6f1f7425c947a9d670c3c8ad4e619ff642747f84a5f88061014b164a5b8d563982079c0f314bd25fe0a4850481e71a7c079495f87fe100c24740f392be03cc4bf854314b503ce53784b714c612f406580f314d6274629d8a5a81e70894079881511e6496225bc6c30802100c07284b692ff257c4bf807d13a13abe20084030d6e12da756c6b7095d3a86072937c9d3318446ce417f82fe0d6a74ac2292a5d3a4e0ef81b29d23187c3514e8d8f2e1e3c3e94e858916214a44ec89d098939fe17d83929cfb14542824e6f8c861d147694e5f8302076272dc4b918bd073e10d8581039d07b63f181ec9cb302bc2434e538d6e42d2725c6830d0a1f4a723c7b50dfd390e2c0942a987300f461c4e41814602fa718c03d1c4f1834317962e83730b1458d40ff837203fc09742a9872e58541544e21807a028405f880d1026216445182a70bae1042207c101081d38560a9939d2ae5384e06d87ae9c2344545bb92009c1f0894b5c4e03981a2b7c03e8b349c031d14b27493b9276568a218c4310eed379630e93e28cd319a439a469381621a4c1584ddb863a0c8c193916c9ba3374418d8321257d37468ca831522e9373e39d92789b9b0544af496ae9b935cac4584d7785225a625a6c0a3169934ce2fa85ed0ce533f62469588996304c43774caf8b7a544a64dd50f0621324e25e87148a47148c2244c918c2658d2647c22b03b5308630a9612983f040c41c83210bb25902088c045022130760659002980f1cfc1be837f18070bf41c94bbf878652ec0cd953a977b0a3c3a94b798f0a5b3248dc283050217ccb0c487f90fe246a156c2ad01525bda565c29b23911ffe3ee9259097e1ffa562c3310725261652f8a5d0059260e4c2898300590a5632b829493e305ec4f3c21f1a652726198837c924f5a8c1084843807a10445de80bc8c4f542c247434f8c2a183c97442f38c1a52d212cc03b04b2210c05d42718be617ac337426d8bf217c43374269848a45ba129d51f03ad08360278627083d07f60fe8ead07d20d3c10682691c823e1401d82f31cfa09b479195af064e094c64d426d89fe0fa418d826d04e2326a179c1fd1d5a390401d8f85041a09a41a784ff07ce0fa4a748f2304da09c464d831d1f3e3d047098c0684e308ec17982eb04ce09c44f68d7684db0fa41f58c8f05d63242134ce41062607f475683eb007609a412c95931d8909a65628f2304d2040473e8bbf158a3c8c1a783971ec20cfc7a04269907e07f4756803b1f0a0fa413689f107d6324427f823b0fda09a4603426d958a3c8c1a781fd1d5a13fc1f582f31e82) (ReplayFast.packedGroup 6 0x195c015422d845a51f2335c5ab07b65c9a300cdc51b6e12e46e345fd8a2a108a015c22709721aac01545f7a54a3824ab945ef859e0b822e5c7570ec21f4a2e3c60d00c2230432d84b9120a156e9cc84108a73108c73794d4896f18bc307828d0cb910160208b4a88071cdc3244401809202521ffc28f23810d8653e8a8083d7445498c81c7231905f612382450f160eea079c1c5183d03160b5874529d500ae3ef8e32803303142a08019018a15044144021843e498c9ae4019930a006401081e6804f184420840219dd6253200cc74f004200640798027130a25ac0628401005656f416e85430a8e07ac5218a1904ce05f20f5c22727ea223c413887b03d628fca58897883d718042f785fd0bee54744c496e312e900ae062866b07fe1004015942508bd009e07980270e9e00640f5898482fb0314200840515464994436882710f6556c55585390e7214944c8814f043e05f20f5c0c5080228ec4b195bd05ba29e450880d30d62099c166886d10d221ec445955b11ee29ec2988a8281e72a1c00c8a450e9e0084062896b0a86151c5568995156e1ccc0ad954d1046209c43c888f06c2099c50d88f701e500ae2a580c4804f172c010898501ce031444b8900804303142a280c50a8201dc00c8027150e00842fb828713aa51244a94027804e008400c85f7050e03142008771150e27544c08a3b05ba01ec50882670056499c1489449237900ae00c8a3b150e0b745088267080256f453c840303d6333c306802a83d70ffc201925d0926497a015c267018a1d243168659120649943f7886d2cce10ba013c97f1301006606284b7070610042028e570b961dc44b68a87144217bc00c9367130a10044af95bd05ba171c01385fd0562511c10f802b00420064201840513aa29ec4fb8a1114f2487c0a983cb04960a6c1f681eb1126222c770886924ca0a3c912855b2439171e10f802b0042009c00c8a7b13ee054c2e3495f930a087c4af888f104e25fc0be815314f525fe4b1807d13a9257e4c293f51053240406241e78fc2079a2e3c3cb206512de06284b70a822a1a25bc98512be25fc062898d0b8e511c25b94250802101472b85cb13aa260453d815310512636a12814f04123abc2e589d5130220a610f882900fa258a414c401080641ac836817d1052205453c8493276e258a4bfc0c50a82031439d87e912be25fc4c1c6db0ee525fe00c8021012e5124062876505ba511c81e89d492bf1514062489792c6088c4a687e10b9a257c4798a79102a12dc44b8a1092db03142e58545130125ae29a80c492d31f8caea495f819612ec9b18c9c92a71b6c81e49518f821e8a480c53d15051ffe3c083d70b4e238a3a7c9d50b97150406245c78e760df22afc7bf0f4512a632b967c894b087cba74125a3ca172a062c985018a18042f785fd0bee12940928a06894b031425284a91575129625280c50abe2a9c4b59669097e299c55f455f818a12944b5855f157612ecb34455f818a12a629d8a88894b0314a958abb018a18042f785fd0bee281c25480c5094a266411089850fc25c7c0928d548953031420084032e162a9c25c8abf0d3e2a5a252c0c51e11049606283cb079e16844af89c4818b03142a18125018a14b453d40c58ffe14a4062869f14e9031620084050ffe395c4a8874f024a376c20189690952157c48080e70fb2376c0158021004e0064062966d0b8e26342c0896d14be260a062c8ef117a23c449587d9130228ec53c81510e5e5aac062954712ee2ef401993f919ea12922afc7d90b62365c4a9896311de08944c08a8714fe29ac51d8a79117a054439786ab01961fec2af88fc92a759b4707895292ef0884b3049698a521ffe0928969155a25443a785fd0bee17bc300898904421ffc54d89678972296a3ffc401080612dcb858a150ffe259a4b4c1250d3e2a324a8c1250a4e14ec53d474f824a2aac2948a82824b049429f8f070e9e04944a8896912c629d44bb8a110ffe1a7c54349779c1e23e444a93f501e525a62a1812492a3150c4a6c963097612fc53c8a67150d24067758a868e9f1d3c09248cb8b5614123a7c5431bb6009c1ff8a750b4e3b0c3134125805600840138019024a260c1ff84030dd3169c24743f58fce52321afc7d9131504964bb8ddb07fe10140a9894d0e4e0fd44dc8215024a208c477835f0a0a047c0bc435f9bb615fc2ce8651155d04966ed897707ea26e410a894d02a61d3c2da887911b604943748a9f096e285c1f287fb0332066c52a96b3074a2904174835e8dd355646ed8a7f0dd214ec55746e98dd2376c25c8a8f0d3e2aca374c7d9042a054cb30943929060484465860b0943233c0f8c91d1a550496ab995591bb60fd44a889771372054c3a7872d0b6a141c1ff81f113422abc3ec854d133e59b447888f5104e25a454f84a112021ba44bf956d023e04840924969896e3b0c4b48a16933f031c20084030932267a4d0cddb0a7629fa4cfc4b1153d25560a98a6287eb0fd4413888f130a1f6cb0743f587ea25340a989850e4e0ffc202935d023e14142ce85a715250fd64a6872702a625dc396850707fe100420285c10fb208841fa854d1d8625544bf8179023e3bc4282497f80ee55324aac2210fb2054c2da8823104e236c47895592ae61944b36898b0aaa25fc4da8499106d2526a32865087eb25344bb874f0442)))) (q (q (ReplayFast.packedGroup 6 0xf244fa42e5848e0914a1e899514910b1e4a682c7048e0914a1e899513e90b1e4a68a05133a086c1238245287a27cc0cd82e51032091c122943d13e609048ec839904d2090c8dc82c705920e7c4f789f50b6209a41f2824704861f844318893111607d448888fc873f0e7c1344819929a28144ce821b048e0914a1e89f303360b941218957103248fc1cc899d04d227d4431889311162224434926513fa036c37d8e1308c224b4501944d13f524b62c0892c903309a44c882470486380450089f5138e218c1468893103233145054991873e27ba4a6c2e504d20a6c2b0c247048a50f413482c512a62932195c69f13f50b961728247048a50f413482c5048627d450289c705be0b844ca87e124660fbc19582671116412c4f788691c024e7c4a695bd13f90b961238245287a0b945248995048a09a4123943d058a273445d82e085cb15841e482e504d20b1417088bb139e278443194a71116277c434939f13b2527c4eb48bb848a09048e4824324660a3436d92968ac30b944dd82690ac2091c122943d04d209042f882430bf226a44ca8863294e3c0491991c9111626dc434877f13364e7c146832b136649fc94b904b2b7a115445d42e585ca25944d4498f8d3e26ba4b2c269058a09141e490e30172259434f82e285cb091c122943d04d20b144ca90e305ca1a7c4d780b912c9263690282b9223126268dc9233057243624c3d61b07d926160008f6e93031faca61496d916a4fca4b1c4e30ae9255e13482c505bd253e3bb8626929b007c2fc8453088d244639496f0912308a44fc481984d20f94123824304ce0b1c4f78e011b9e28044b885b52a211bee1348561858a0b821cfc267138d0cae1208243048a48cc14591c884d32534195839f04d2158440c84bb12ad15864b182dd13b212e44f14269873e0cac4a686fb12ae0b7406c8269138e273c4f186a50f82089c2b089cd07821c522b0c17d130a15844ef83bd13361604a7c46fb8df60cac4e746fb8df60cac1cf8fe1072a22444c482252971224634f89d68df70cac4a686fb077a26144e646fb929a0cac1cf86fb048e090c12294f911221ae44e682db04064ca2448c96d048e29640be8a71130120664b189d88df708944b182470df653e46498a4f02fa2a742c08a7113651bee4b183bd130a293c4f988190c9b090412282bb057a47321cfc32b12da2782195c94d06560b7432686db073e007c00b824304822c2c81f464d929a0cac32682dd0d3e2592326c94d12c60cac12186b9048a0b6c104864d12da1a7c54846e7a6520f72326c4bb14ee298412382430c9a38041bf8a990e764fd455283fb0dcd19365308a3d0c9a1b9e2a189868c9b0544934439f8482090c4c94361819649c2195c96b05ce0d840be894d01b209a43e087b912da258c12081a30b2a19344cc83dd0f461c041958a6114da27d45348a1d049612e4900432b929a26644b686e7129a266406c82690d4a25b44b1824104860e7c5ba812b0c96223c448903b10ee245437d8911097227f41958a2492232814515832b84960caa37dc94d12da258c37d895f137628ac5408127131d1bee4d98a2514ee049c37d89868dcf090455a8a09137e28bc431824b111e2234902887710ca0cac0e391e28c9b165411581a726be139c0ec439fae7252445ba4361929a036413487c10f9a1a944b6896307d600941b0822b01f215841cf8a4914c229b44fa8a6514d21f7425c86cf122222040d185ad143a189c1e295010c9a264451c439f929a036413487c106c2158411580f9004a258c123801f048217c42fc8017073e15fc31381a3082619c404b813d03be1e7c0ca86e727ba287a373c6e7048e09048fc913d23ae0c7c50f46e7848e090c1469251247a0c7450f464d803e005c72f8ed08ac3091c12295ac873f253406c82690d4a0d844cf898d0fbe0f7c4b18237134616c411389a110c65ccc4a78a9d149e224c445864d0ca6067c3bc8889110223f42b093b9073e1b9c9f9867f2a09268e4a680d904d21a941b0899f131a25b44d18a04931f1bec4c749a392da25344b18aa101b208ac07c80250bfe121c13486a50482068c2d68a2b0c4e092c095921b09262a042279216931b25b44a68963077a26144c689a1140a0f0452b49a1844e3ada4cfc94d12c6009454285ad0826189a1b0c94d01b209a4352896d1332267c1b089a1134650ac55a49a38432253406c82690d4a25b4b99865728562a042a08ab8934325b44a68963136626ec4df84b929f10d86012894d12c625b42bf862708260d844d6499f92da25344b18a6114da26a45328a690972160410d974493032ac455a496d929a25b44c080d904d21ee4a614999877a26144ca89f513520f245244995932a26741e189f2932b0f041e789a48447088cba74991848e090c12282010406456a4c6c9fd0782293a4c4ca0914da0f0452c4981929a25b44c082e6930b091c12283b3076a080c3e082689303090c12286b90fd60b6c0fd94c092ff0904121897993fe3fcc7f8497584120b6a4b6c53b14e525ae2f885ff0d45258e07286c304d1257e35584b92e95254e34f82e09203090c48090d9051a446a4a6c2e10d3e284a480c243048a0ae4919828d252d23de35582270e29225e5bb911490db091c120882982860d5a0bec1b102f91d86123824507ae50f23abc4731a5d1d3e35e82da8057) (q (ReplayFast.packedGroup 6 0x38aa2a5c3f72c2600f4a47438594ee42ec54042a3a3060a3489e419984d2099c01489ef13d606bc0b3819904d705dc1c2419984d2099c4f7816713e6090c1238e2b141650ec4b88e011402252c1358241048a282413686570fae4a2c95b910f23ee17dc15180a103310e161ee8174835f00a40ba83bd04d20b140d7838505c20b7c4fa8a0b02ee1f6c1ee899d07de05f410c8893140623d4a658a050b02194211bc0290486091c134826713de380450081bf12e2054c0ba83bd070627d4505821f24321cb4147967c837f091c1218381287500a613487170052152c1c08237037e099c461819512b106fe0ba87170a9608dc1a0833f005205bc0ca8269048e0904121895912fe4d1414d82b9236a44e40df91c48e2f09a412082430e2e099c8db823711751c5e0148247048650ec2a587f90e2e230e46182688ff300a412382432876152c13487f911870a6c4a947f9848609149188245051a08dc945454b805209a41628175048e09142a582e105be05dc1ee9329032a033a2a5c02904d20b142a582e30db6005c00f824304821fe481e454b80521514014854b011e091c121943b02ea180c2f885f90ce622ec46186fb02ee1b541ee826f0a5a1d1a4aec963091d152e01482410be2090c2fc903d0db619c42a5866e805308dc014495382ea0f5c51b416784d20b1412382430bf209140b34717848209148e3423784d20b14ac941af84d20b144a9817705c100a638b8269058a05d400f8241048a005c11b82e12d0605dc4a9833f035e256404b84590f4200a42a7895d12ca25ec146913b217a472c8ea81c723b525ee1238243048a48d491d90d3229e24dc9174965848e091494d916724f643b449b92a692bb09041218245254648dc14691d08053180c01494de92b3090c1228241243e40dc8104953803209a4162817505c2180c12385f104860e241c983dd0e762e5c1bf820b04dd06be0ba826905360b1417083d7035d253610f9032846f090c120903d002e007c04b8459117605d41348247048208dc121824523ae471c8db90bf23ee47ac14f826b0f3e0fdc3068ecb2c261b94a2047178486007c12080170e2e40f429480968e2f090c1238e010e2d059e1bb816704021efc1dd49119c020e42480c5790c4d23fe27f8ef50421230e1208ea89177090c122887911070ae4918828d251521e686b828d221d21ae1028ec49033036c74247f789fe32c23d2c22711851cce3ed970085cb136417242518c060942291c6430a451cbe01d8c9085e7185417944ed844e13b2356c3d72e79136e2c784da80030004744464d80023e2a2d2c0011c1516360008fd08ac300047e6453580023aea1cfc0011c9d0e660008fb4865700047e4430780023f52178c0011f4d037600c82c504d20372177c03921a10b962fa96de857f1f64aa842518e7e0c1a127c291275105de1348177049e0a6c195424f848e29c40d7417784d20b1416f824714e205d41de82690b4a2cec128817713ea3a744fe417782ea091c53885a516760f6c0bb82510496093a128c175077a09a452b8a6915424e7c43588691106222c1f783ed0f4a5332127cb3b02ea0ef4134824f14c24e7c15f886a849f05d41de94ac82ef05d41de82691456287474e8a2482eb09a40ba85610df608c414d88bb02ee275a118c17713f50666128824f05e20bbc3fb417582ea05dc1238245287a29341e08a5c82ef09a4162895282eb05d430185f10bfe17e4b72417592ae06644fd85ad2ae2033c03b81df023e52ac50282690c06091c2f885ff048617e404789c712e208840bb8e0113de099c0a88175104621e4aa98535140d05de4b88957033227ec2d69571019e01dc500815303320b94a558a050442091c122943d13e600044ab826907ca090c2d6957126aa077c0d3811f140605dc3bc88270d3e282435687dd11fe1ca4399823085cb06644ab839f0b5a55c40678247048a50f41cc89f305ca069c501877929e228143ee85b126aa09a435683e50c0617c42ff82430bf2545c394837f13de1ccc3978a01140e14d40cc85ad03be066400f80171ad10e7e17286c712d50b9617289c707330904122864d2a5a439a172c247048a50f4172832b0482090c12286db04e50b9613482451412296414d864d21cd0b1e06d88528583091c121815102a6272c70089da84630dfc4f74199858e09a4162819929e20b020ccc1990be217fcb014199848e0914a1e8199134a09a41208231133a2b2c1188199133a24044cd42c185c606644c74231848e0914a1e8199132a26a20ccc2c70332532c37d41998332091c122943d04d225641cc895c8333091c122943d103206640d7c69f149906660cc839f05ca0b1c160819d0b6609a410b80c907ca261c12382430b1a27bc70089648333206417282c7033206bc118458d82a22532118c7e70b72091c122943d14a627cc3bf858d01721e8c71e86d50fa6174c880875904621c9c1c641af873e0b04195881883330e7c1728217058e091c122943d04d2090c7008199035e24442da8f0314a20a6c50041af835e0b044b2ca0102a6253629f89708583085c13480c901720b020d7c247048a50f452881530a7e25ea0ccc7e7048e0914a1e81990336294c3bf858d035e13943d1491184d203241f2898690334e84134439f81ce091c122943d149209a44fa839985362592172c2e50786) (ReplayFast.packedGroup 6 0x344a432ce790ee22fd2161c57f0f861eec0ff820711ee0ef409b857f122a0b0c2a08d648587218c44688650e3624844af82c3136b150466a495f8a823172161c1ff040e092c1618771290e0032490c7bb0f92260a48ac1e903c615fc6768af7072631cc1258ea883d307a42de81e30fb204dc2bf85bb0b7e303c6368c6918d62c8c3968153044250bc6178c4f07965ab4431959d0aba0b7461248f78f4613f40ed41e98afe04dc0f1874903d250bc11385bd0fb21d242dd85bf15ee0e4c75488f719ca338c6738b370e5a054c9348ae105ba325c2ae93f491ef089c2de87d90b7616fc12593f51a42348c68f8b450e5a054c1fd855d11ed07a60f1857f199650bc687839304962bdc75441e383d2078a47bccfb05ba2b92419c5b90b7e520475e4557803602520f4c57f26f1078e0f482be839b063c7544137826e07340f181e98b0216ec2a18d8883c716e46e185451b8a078c4db826283c715142a18674839b04dc0da89b103c6047c2dc85bb03d233a46de8dc316da067435582151aea57fc1e78893106607342ab800c83d304dc0da89b10b7626d42c0821b14b636fa09bc1e309fa15fc0f181e9029213ec09b87c30f7616ec2df87a311b226cc70d83bd07b223dc490830f122a3b04752902d1d71245648a831d1fc63e8c7128fc6922b38dc7968f291e4a30842a891c28aaf192cb9941e98b7216ec4d88bef17e226d40f48b17057f150c5ee41e98b722fbc3ee89b104421734479891512be2f420f1c57f03fe081c2dd81d91362078c4da855717e21f0c3dd857f13621aac3ee81e90f460ef415f871517a10afe1138bd083d316ec5f689890b5e1c0438d8bf30e5a0afca1c95490aa607a4b1d45578afe081c0ff81d903c616ec4d889b5138a071c72841e38afe081c0ff81d9138a26c43e6820f0b7216f42dd85bf19d236f46e18bef0d5607240e081c71c7e23644d9879f1c9a399c2a885571caa2d0426f8e3700460c7c69283a51aea13ac6ae81e30e2a5ccc681849305b6099406649c7849631ba4e2c57f040e07fc0ec89b10b7627147118bf50b7216f42dd85bf19d236f446c89b30c2e3a1c35185510d123a3c73884df057200544388e68938b26d474549c1897250e24dfc5b90b7612024decfe3064e3b024dcc9bb1d3639a418e8e7491ef16e42df8d271a4a347c4dc88f71a1d26ee7728f3b06363b324dccd270972347a4dbc65718dd26d625c8bf10b0236fa4d9c5fb0bda1a8a4d8c5b90b7616fc6d88db30b022fa24d7c5b90b7636f45f7855103923dd24d6c05900b603324d4c1011e49269e305860f1d9926267648eaa824b04944c446cd8dba1b324d2c5bb03461f8c3bf87d306971a64350873485970d2c16549a38c2a377a4d0d1b724a20c7491e499f864e45aa284c1530a1126760b389d68cc305440a98660933301c4a3040f1817203c24cac60303b125fe4b181d887e352ac635897f15b6266463a899518fe32046098c53281e31141e094a7184e089c3f083f1112623d416e8c8309725aa24bfc99918ea314c6408c13097625fc622899b878259a24bfc5ab12fe0f640ef49998b5625fc4ed8c6b212a08aca078b3b01b63c640ec82e10c6e0b1c25a940900d20b6c4b1808d08452656640899907b231140d385ab12fe26549b08ada932b314c3f08c132642224c47a8c530fc2265464e8c74932b1dfc4ca49998efe069c62985ab12fe323c56d8c810fc24fd444988f5193a31d44cac59718d52646114942703ad25fe4bf8c5303ce314c4cc8c7513222b6c3d28994933312e44cacc6b0d3e320a4c8cc530fc204f4593811f1676320c4c8807713e1264625c87a518ea3c6456d498f84ca506c31e8130930f038c016497fa95632024bdcb1b09664e9a4b9c1750de617fa4b8d5ed0859135608184d492cb059c4e748ad8f8e1ee43b94661915a26aa32fc6610baa197a334c63f2365006600c866882230064088456d803215b20d5c0190355094e00c825292c70064a8f470f80321c3a39ac0190e69256600c94e692a70064b96494b80324e8a49ec0191f8524b600c8f1a9187006451a48bb803252223fcc0192ae91d8600c95628e2f0064ab246fb8032559a09ac0190269051e00c81468d670064a01460780322d3a181c0190605180e00c8d0a8bff0064a2845f180321aca2c5c019272d09ae00c893c846f00649f341bf80324f3a0afc01902bd057600c815c805b006401641af8032181a0cdc48b11b106660a9894c82cf09a4162816705bd05f623982c682ef11443384167805206640be876113e6059c27f8175077a09a416282e113ea05dc4ce87e5034608641f6888f1126222c43d888910d2556c9328a0113fa16f4ade8e1303361dfc28d87d28337006423086030be217fc2fc8a030b161de4a78892d140905f60148175077a09a416282e105be27d40bb83dd133a05f410c8a0307da224c47a94cb140a1f844c54167805227bc0cd81af02ce09ac37d419b8052090c12389ef1c0228040df871714161bec014876113e61cb40a98313033205d41de8269048e09041218177133a27d410a819b0fb659fc90c83ef052201ec44788930e4e46d48e288dd1dc21b944ad9572833306641348267005205d41de8247048606fc4ab89ef046e27d438b83771416053cb978077243106fe30185f10bfe17e44f781bf12e51c5e12382430706))) (q (ReplayFast.packedGroup 6 0x32424a8313068e0ccc5fa840f051a13942c4440f8afe3ac475289450c1a1024020840e8b1303c4209855d0de2183cae88dd703923d92266c79f01910a86064854305421d9c4ee42f781e2104c2dd85bf1d3e39a47588ec11d6a3af411d804107ee040c030840b11321fbc3f686af013a542c75c42a18542114406484e509fa12542bf81ff040e076c17b8e691d823ad475e89450aba17845fb86f31cc63ae217bc2a10a86260c22880c909ca13f43b3864b0e02125417b960911321fbc26685af2afe17141e885888b8b39ec76f8f711ed2178435786f31cc63db22c4d609113e23a444c87ef0c2a0c847368e831be23a2c2c480611fda12ecaf845af93620c844db44cdac12228c41080430afe07fc10381db0b7a16ec2d0897d0ea226c44db89310392237c5888bb9176e04bc266955885ef15fc0ff820703b603c420985b90b5e16ec2df8dd91d023b8c7c98f651f0638147c6832103920a2c2d08bb517762c445dc86610ea212642e2855517650a864c184510192139427e80f1082612542bf81ff040e0c4c199834103b6157411c89bd1d023b8c7c98f651e4a3e0c7028f8d007e1bc41fe81c90dd601845fb828b025e3e2440d955510e621bc3f68f0b083a0a8417b49bdac12010c4be88a3104226c44db89bb8de2578a4dbcedf051637fa4d8ce6d051637c22aec0f1082615fc7348eb11d822514081813780824ddc09740c98192157410587c913620dfc198813693631dc40c78390935f03b4554498388ba06544c4455d8f92082c4c1857f0a0a2d041bf80c90ee215746bf49a98b7616f44dc9061137a3a3a4c4c5b90b7a1dc42a64983819203c42098d7e895b16f42df845109592486309831d2a1924567c495551e151de637186e50ef23b0213bc5bd0b763ca48308fba8193125477a8263134e03c42bf81ff040e245420980c91c5200340e3811f03b203c42dc85bf1d7a2f8c34f839c8193098c2bf81ff040e0a340648e67001a071c08f81d901e2104c5c140c984c60a3406493e101e2104c193803f202e095cad2884502de243c27185b90b7a572472a40c984c60a3405285af001a071c01d83271bae095c004883f108e2114439881f1022243ca2d827700060bbc1f280c9043a03f4386491584c6269c2bf8825051a24547d18e45001a071c08f83270a0a375c5a089a8922b209413189a70afe16f42dd95b71146212475f89151cce003408f93651375245619388f7801a0c62412c57f1d9a3ac4714800d023e24dc282877996823a9233bc31f0ced1cae01184de8c4b189c009872a8a1337fcab78f64893f18943799599061912566fa84952b82082c3e4849d06fe142419e849e8ac715042aec543072114263e187bb0afe1e8a24fd58f071512762bf85bd0b76418419782610a0912563b887c904161254197837f1bca0d141c88cc70afe16f42dd85050a8634cc26f801510e1125630e80f10afe16ec2df826126ce004c31343e184ca37841478df285873ca479584931e4d07a67168e6883c741847a9419f843e142209bc18f0ee20e4a078c57f0b72081c2dd813703c633a46de855d1a4a07a42648b41104a0ef41d2942f0e4e067c6ae8bef1aea08642dc85bb1b7a1de41f087bb0f9203c46e289830b7216ec6de85bf1b6616f46dd85af070e2db40a9849d07d903c610c85b90b7636f43bc83e10b7e36cc2de8dbb0b5e1cb43ed97111126222c444888111fa158ca6b8495093e340c07882c2893b223c44988dd111207d4287849d0ac520962bf87c30f7651e20f4c1e30b721574692857f0f861eeca3c81e30b72157469285bb1b7a16f46dd8137077a067c1ed8bef11ee047c0a181e916da054c41248f783c624542a088f6922b16e46c548f78b72078c2ae8d251aea37143ed857f077a0f6c39385bb1b7a23dc2df88d9111a14145f785bd1b76083c0ff854308b2115c5b6934501f2098c5fa96c5160a071c1488ee91a6a395247bc1e30b721574692857f0f861eeca3c857f0f3e386c66385048abb0c4c0f181370afe157447b891515ee29c438985b9152226244908d4293131f443e1820b0f761f241bf898f0bfd24862dc8ce91aba0bac4e38ea4922b23dc2ae85b903c62a4467481370fa21f0c10587bb040e1f245f787130f3e17fc1e88f21076e263c6ae837f2e2923de2dd85bf11b20c4c2dc81e31b7a33a42de9061122a402447b49158b7616f483089150aba16ec2df88d90b72078c6748bef0f3e0f4473d89af1ed924562dd85bd20c216fc46c83130b72078c6de8ce90afe2bdc47bc9c7111b3ae42a88ec08abb16e40f181370d3615740f48c6f062616e40f18ce904960974714419f833a067c5f783d91ab907360e68e688abb078c2dc81370d3616ec2df88d9062636f467485bd18de097412589bb1d7241842a889bc85870b7458241e98db600320f1c13703d226242dd81e3058623dc4df89b1111a08840a985bb0fc25b245ce8bed2d5a0f2c25d8863159a2f742a08bf305ba1cb42ae8baa91ef07a44c485bb03c60b0c0a989b1026e15fc3e187bb0b721c9c58987a3077a22344319669111e224c25d882702f223dc5f68b0303763b8416e8d0091ef07a44d887c30f7615fc39387a3077a16ec44681372cd212ec1eb8581173a2f1456694a705ba2eaa446cd7317a10b0e84f8b1683d315fc0ff8207280207a416185a10a82) (q (ReplayFast.packedGroup 6 0x228c4108407039a03242bf820b0f9257040828003093604c428280fb168237e41bd9442800707a408295c104c6183420888a31042101c064857f04ca000c2828b411e3e03ee0648101025a0c7c7af400381921f24105837d03d20414131860d0822228c4108003038e03ec2a88e368677374c7a340fb81921f24105837d0676127a001c129000603ec0808103062618acb868f2c8aa307a408282630c1a10444518821019204042f0812889430c7ca2a440583d2003471441cd81e2073420981e9080a041413180c91e86154475441cd83d210145fa84a1020a098c06485b90b7a153427d8f43039a1546ad1803705222c644518e491016574a250c1e901921eec3e484fd0ee510160f480c90f761f242e28551080a12842728772880b17142a88b4103d2098c06480f108263d0c78f860d020210142f0c1c71c75128608f84a08b8b032408f81e90f9217140f684a08b8b07a4131811f03fe082c03b80c9032e132424a8131051e03c4209956f1e8512860ff820b00ee03240cb85b90b7a153224ac1e9019203c42bf87bb0b7216f43e487732aba15320f4c5e1092a13ec07884890b8a12b47418e871d1612840f445e18afe081c24a84fb03fe03c40ec84890b8a12b40648f471e9638ec7a781c717ed171624a84e30aa303247a941e98aa215fc103849509f607fc07881d90826083c2dc85bb0b7e2fdcaa78da103d1128624a84fb019239e42bf8207092a13ec0ff80f103b2122427c84ad0942071c6a38fb31f8e2fdc7eb44a19cce39343718613064e128471a4589a6ea233c4424495892a1622266ce2901da3af224ac4cd09ce13f406485b90b7a3d4c7af86e30c22171418984951bfa11740c688310a9a3aa43a496332b6d12562e28313099a032424a942d1d51125626684fd01923d7c3088939113e243c451880b006e032426684e71ea613f47af86e30e06032424a874905ee016c0408e3b01da3d3a2e2c4cd09fa03247af861109ce3d4c2e28dfd1b3624e22e2c4fd01923d7c2738f530dc616e42de845d031a15343a489232b8a3aa2266c589019215fc26685051cf22d040648f5f0b5f3c7c49b8e3a8b1303247a144cd899a162474080391c89162601e8e188abb157402080371be1157674080331c09133606484cd1e850bde14582f71db513460648ea8899b13343cf80c909a214267548e7906423cfa268c57f03fe081c0ed84e50e4e1344734855d128a2ec2268c4e50192582445188211cf23d4caf28f3e899b134424e840b11462084266833b09ca032473c8f3f0de2072409b44cd81921394266849f1cf226ec79f44d181920c4c24e84cd093e39e479f83171e3d13363b286190192082c3e4837b06fa18f44b99434893b03c42bf85bb0b7e189224ac4ad01923d1a234d0611f51119e022814c881f1a7c07844098c7a19c21f0cde52b8105ceae7848682ab0d8c1c740c9819205cc0aa854101e2104c2de85bf2852117c17bc63d03831b6c9f2417382aa03c420980c904ca15fc4c1813102e6141408f88f682e70324132898302620554033854301e2104c26484e717ea098c078857f041e07fc2dd85bf091e189c18c9555002602740e3809101ce36844d388251352210c9f6825882ab0324078857f0b7616fc0aa8edd032a59c43134155819205cc0aa81c109f6138c5fa80f10afe083c2dc81ff040e16fc0ec869f01f2365c7eb8fcb1ca2071c078857f0f861eec2dd87a317c2351c244902b11190706064817304c605542bf81c10c1a0bdc70f83e1023e0a842828b411bf10f860b981c105ee00346f642f782e6098c306840911361fc405280c902aa16e42de82f717ea04140c7854d0e92247c41242f784c6183420488a3109215fc3e187bb023e14145a082f71e763b1c752902b0f450bde13180c904ca03343068409113200dc02d83f90b7616fc11f81010fda027415082f72a163f1a17bc0a31ccd0a86204889f121e1db20e0c17304c6032413280cd02aa16e42de8fa31c0a182c02d81c11d625704082849d00663c9411f831f02021b94150881b123a04b4302870885430fe405285bb0b7e1fbc3f688fb120a027433c8467090e3e220e0c26303820c9c0068e4483830a4401a80a50b7216f448b9387108e1d2440493a50a9905ce06487710c7a20d20aac2650fa21f0c3dd898f11ca04c2064c5b90b7a03240e081730ed205520b9c173092a37cc74f81c1019216e42de84f90ed21534758816f0542098c1f0956e82e703240b982630ece0704150c6db0ce905ce06484f9054203240b9828d038216e42de87690a9a05bc0ca82f712fa0c843cf850885ef16e40e085bd01921da42a6816f09ca0a843078173051a3e4c08195a5064237ba150c64b19e60322083c1071b4d070626682a11dea098c24a85bd0b7616bc5fa81c1051a0f8420785e120c22dcc17b41c1854216bc5fa84cd0b12098c0788413019212542bf85bd0b76070475889450c1a102444f88e9081e178483086f31cc622342c3440f81e2104c2ae8b41081d07060648495054213342c485af0afe07fc10381db17ea098c2e2860f014a1c042de85bb081225f444c889f113617841909375119e23a43f890610de63dd432d865d1cc6040c7b68e350aa2178c2c3858309a211a40e089c08b8b03c42098f6503920c845be45af8542193c064458985423bd413180f10826) (ReplayFast.packedGroup 6 0x103600185b90b7e0b3c771828d18f2070c628418b800639141f082631f1a1014758883b054a04145b98f8305ee3e24249800d1f4616e42df82e3058a062c78582cf1dc60a3463d88ed15b1101680a810487c304144c18f42854b04145b98f831f1a0bdc7c4849300ee000c05b85b90b7a16fc34f8daf1b66361427085430a823e4c5b38db70a160884152433b80ba5bba17bc0031eb602da152d4f50ca10a7605180a11229081e05a897c82531b8c4d14105820a000c05b8129080a04140948df31c5200c405a8003016e13d42708ecd1bce3b02094c129016a0a9417b8207000602dc2d3829c862f03b420642f785ee0be40648e8085ef000c05b82f91c8a13d42708fa31f26184c08188391eca000c3d080b6854b000c05b82a509e63812152cded016a000c05b8c211146212479982bd0f4237fa14ec6170ee21b6c13886a2841f21043f895f4839f06740e7420b8bda19ba0ffc035270d078e306945e825307fc1058129023e065c1078003016e13d40f1420f9bfa041475482f91e86083c17c8f43016a25f42a082f6841f02d4103c263052225f2082c1050006138405b41e98c221282082c1051ea600340828f5f0dc602d400180b709e613dc7a1855d1055078e7af80b5000602dc2dc85bd09c213dc2a68f531cf213cc3a486e31aa23d0a0aac0b51d163f5c7e58b431f1904160aa810504c60f8405a8003016e40ac279855d0632078c30684f509c207a4ad188a31042081c7bf8d9d1ee9081e05a81c5025e1bc4197941e83d337fc70f8e0d2c2e4fc4a3141e383fe081c0eb85bf0b76000c05b819b04c6083c18c8f651c0a3e240e280f91f1a03b45638acf051e124c42641558ee2026c19e87c3040e0cbc1db861d0f9a083c0ff94150db6004c138943505660b6c07c82e2825b2d0477d40f19142009a05ac0b50626507a05ac003016e13dc00680f1016a3b34734812d0e921dc413189a70ef20be4758963328c504b600689a9016a39a40818ecd0ef20a941fe89b90b7616fc0aa81e308ba116409682631d623af474f80a5134e0104a31823b00c222643f688fb0fde027433c86af090e3ae20f1c0b51be639a400689a91d9a1de415289b901e20c4c4868e9f03d2078c0b7839283d308ec019805b02060ff400180b710021fbc46787ed1fda13542328f5b1d71078e15280b51cd237cc019805b099a01fa0aac00d016a3b3415280f1000602dc2dc85bd0a9a13cc0b781950aba3ac46f9861100b61044451880b00fe039c2d38832816b00344dc80f1062602d41938bf510ca260c17c831703d205540f1898882ab003405a80f1064e2fd417c81e90c26260c2ae82a5062e104444c887310ca26e4189854302aa39b44d886352a6a0d741c541e382de2c644868e6c816b000c05b84f3001a3a6c01f89a9020608e415283fd137203c40f4861503c61dc44c1831700b6104444c87ed053a55fcaf880b51ccd0a7600680f106260a2c4868ef883c700340f48e9b137203c4189826328c62264451889b10161fc419d8e1f032a078c146883d1de9078e00681e904c60a9474d94631132226c3f888730fde029401f89a9020608e41fe89b92afe50143a4812d03c63bd43578061083a3c1414e87ec86771fbc1528615001a3a6c01f82912bee078a152c0f1062616f42df82a5067650a42568b731dea098c18b80a505f207a4ad18b191132226c0b788730fe253ec48f835d2b550be600184f3016d0a9600689a907fa000c05b8ecd0ef23ad417c8e69095a2dcc08182631be6269c14789ad00660a9444c95a3080b13cc75842a584761fb404e80a5047621cc47d87ed28b60a9416295371d450cee0068e83064e3eca18bc00d1c3e0c9c6f841e9801a3e8c1938e8083c73a2c0068fd7064e3af2096c0f106262432078c00d1ebe03c475483270253032473c40f181e20c4c096812904ba3aa2094c00d02523d7a0e6c023056504b6311800d1ebe3aa4094c327025103ee008946c81e30c4c04d40c9800613dc05b400d800613d405b400383d2000c08f800d019238ea001c00303d22fd413180c901e23d0c30680fb025a3aa4ae8879f0a1104b606484e51ea6040c078849d01921f2410581e9026209941be826301e23d0ca3188a31042010479f81c9025e0c4c18b849f1e3d03ee0f48263019203ec0018131051a4054754400383d22fd406480f11e86000c0b784951ebe2d042d740fb800605bc2dc85bd03d22fd413180c901e23d0ca31889b0fe203ec2a685bf1bfa0a3cb53849a81f707a413180c90f761f243a487730a821c8438f8131025a3aa407d828f294a37f207dc0c901e23d0c0f48263014a24ec07d412d819203c47a181e904c6029448f828d01f737f4ad0833a800703ec27c80c9000607a413180fb02620a340968ecf1e3e047c124860f0b7616f48308f530206569428487c9041609941be86f306260c2c1d08eff07fa00fc0e68dfd04723d0cadb8b731132228c7a388731092018420e934d053a003a096c0c903d204a60068e3a81f7032471d81e904c6000c30780c901e23d0cadb88a3104203ec00640f183d20324078857f03fe081c20984fb02522fd2001c4d1000603246638f42825338ec0ec81c71e9e16e42df8be3081e0e7207dc0c90b7a16ec0e38039025203ec08181e31e3d000e001804103d20414202400389a207a4131860d0822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6422d932891ef1d0c39f81ae91db06ac2bd48e58a3650a2347c68f01991d8e0648caf02d91d663ac8763019922963a380cc913b1a240d7488d804605b2442c51f0a99219627b848e84c703341dd82770e8d075613181d503a61c7a426c3a7015a13aa41ec9b3091e0f5ca04483b8f221e64066476f8ebe1dbc06640dd83f6082406e8196906b126c0d186fa90672e542a64831899617fa412cbd90792354a40dc22903ad20264049114902f39f42a64809a6324c548c68039262d1fce39a87728fa71e8c3df87d18c9206fa3e6c74708e11bae9459283250e4a24918928524ea4a0431783f900c2124c375823b0c1a25c23e4c0af2c451f0e8569113223a43ccb0e8bdb004d1eee3228a4a8f13099427f827706e2126c0d7477da8124d4c1038cd28ef314ac211476d8f7e1ed43b945d5806e01642ea476ba1420e4a3aecbe5079e35b22eac0812be220042ea95248ea3205c262474d913a568a398c6190de6334a38fc16d01911c2696f832722ed1896312931c8df71cd409846f58f2a0dba378d1c9240a47fc8ec920313a24db445246ef8c1a58ba0dbc60d036e584a36fc0590c5e57f236bc185032203222adc55b0d5d018e03196be8d9b4fecae6411d8406082408e46698cd22b7a336c1ab0af119a666b84bb19b918ae01d8e408c4b0c9c8c6445b84ee0c321d7ccfd0db618ac1d780f708b657cc0cd445b89f6186c22d86690c4a18e43f946698dae5aea312c45b0c4a1b7c3f186748c4b081431580cd0c4a007400d87910f023a4a312c2050efe03322b8c57110d5162656a84bb18bd0ebe36d845b0c4a026201cc103038e00e42c4881b025d01962fa806700ca00741c483e92abe0be40cd83af061d19869d794bd20c1197685f91f5038e44f2327cd1b1a2a12e468c462b88b6012404b86db0c4b151433a4605835a06a401646038c361fca2f6cca11a1a345c67c8d07294e34622f1c0af0909178637d80f88b970fa40b080c881bb04cc09f80dc8b8b08bc06c80c88b7f319456a8c630eee396a2dec381283116ee15584268b73037416d45af859e1a4a037c06f00d60322150c6110541157601b89ae8ab300e40e393908aa303dc0644165aabe059426f450b808a1272284c0e527b5134605680c8899b1f1c32182c70889000e00189988997000c33444ad80062652250c0030d99127e00185ca893b000cb2f449b8006392a24ac0031d2911c60018e8c88db000c493446980061daa0c3c003030d0ab600182ac88cb000c64d4429800611c2212c00326e510360019388880b000c33643e180061bd21b7c0030ddd0cee00191ba8633000c3ae42f9800651aa0c0c00303010bde001945c8587000cac8426f800609ba13bc0032a1d098e001953c84ab000ca9741158006045211bc0030c050846001836e840f000c688419b80064ff20c5c0030ef90556001941a826f000c9b54131800608da096c0032725042e0018788820b000c08540cd80061f4a064c003042102de00186f52cb502d600182430f1a1e5434c941b035d029601d80392279000e0648002801b176c23640038006041400690151cd1000e00680a5031600f405a8003016e185406484111146212479982bd0f4239ea052c00d000602dc27b8e22801b000c05b8f5b019a16fc08280a52c8a055400180b7001a3f1c7d9849308ba169c6c240cd819a062c30880a5020a02d42dc85bd0dc6517c22e86051aa103360c586110082104444c93750fde16fc08280a52c8a055400180b70b7604c409b8f27033609dc09686af019a387476a4137831618440208411113e243c05a950c82634dd43f785bf020a0294b228155000602dc2de85bb05d241847d4819b04ee04b435780cd1c3a3bb2096c1550b7a16ec13b93f30586124c23440cd825a3c4a052c003016e3d6c08282f7202a02940aa818b0082098c2ac88990fde041419d818b0082098c2ac889f121e183405a81311d9a1de438540a582aa062c02082630ab2226c46288a3109222649ba87ef014a081c20380b500060a3479980cd0262124c21680070012017c02e825508d604dc2f1819d063202e426284c30d96195c6a88de927190bde1318207080a3ae4146813105ee098c77a818b0082156444c886f080e041405a8ef306320af415c8f6d1e1e1a2421289411e520e54b1842f7800602dc2dd85bf03363f1a103c20703160104205420785ee0be417b88990fde081c0aa8105000602dc2dd85bf080a3b34098819b1d720cee3578b731d690be608295c5040e003476642f7820a0cecae2833b05f20bdc1038155020a000c05b85bb0b7e066c75c849308ba317a19dc20711361fc417c82f70316184444c87ef02aa000c05b85b90b7616fc13180a5280a57d43a684051baa066c75c9675092613842d48429085a31e463b8ec1170e142c19d42f996e6041217bc207020a405475a415583160554082845d04c6183405a8003016e13dc745804109ea13842088fd71b363f2a0aac18b080e041400180b70b7216f417b854d031a13d4270816f02a9081e103818a85ef00343a48003016e13dc2708e8b031602d47eb8d510dc63f2a152c4cb0e62144214ecdb7161212ec6e2418b85f2000c722829d054a04145b98f831f1a0bdc7c48493016a0f84131883b00721014758818b01ce103c15c8f0b081a0b82207d5b91c2d09660e282bd04b1) (ReplayFast.packedGroup 6 0x943f486db011e241c5138734920f06543b941598f221a6c34a80250fd2056436a93d1019a10964eb873482b300943c88425004a15040ac442587d21cec25041598d3600943c88695135a435439a89650941009634f81590a8625bc0ac854305ba1e84abb8159045e00949ef82639aca362c9fa888b10d2254c67f92651b09095e6c48bdd0b02362a0acc69f02b107569e580cf00dd05660ea815883b35044a9b801b089107564eb89be82b31a7c4eb802507221b6c3cf86c701ce056427f8dfb1d4e3d647ae80350c261b7a0acc6db004a1e443d0839105ba1b543f28a1718ba1a6c34a879f0d8e039c25081d5089613ec27180cf02b207ec168891f03b223fc76593450c16095c21241598f22263c27184fb0722285c3cf80e701f208ac9a2825707ba30bc0ac96bd11fe3b2c131860b0c8a10964dc91530dbe403a0acc15927ba450c4b88a310c1647e212bc79f06260f5c52394fd0dee23fc76581af0c1618a432d890b120e212448782571a5647ca0eac7e50d2a1a6c3c886db004a1e841c886d50942263c16e8a1718ba117c26585ff124e033c0ea80d701b611220eac7e50f22132c2ff86e10d2a1a6c36d83910daa12844c782dd0f3e109411581d51d96098c52b83dd06262952212c003020a1d8a012c025084a023c4b7ca27137d109634f8025011e289c16e8025011e294c212808701ea1b543c889650e7a56f4b1180af0dad259627f895398ba28a467f4425804a022c36d82dd0daa1b7407b80f512ca254c0438281011e1e7c3d08791031a06544b7892d084a26524b7d20b18b9109634d86950e7a109416081ae92cb56c44f9402585ba00941218067137e0a02486c6ef036e010c85f48ffa516443c15c91f6804b1a7c01240ef809203ba3a0d4c30a990b063a08648804b282c22c802480531d044c4402580ee0ef401289bf12ca00a44b782c1129921e692291eb051a4ba2388c879217d04460a78711189e477459140259416023404480f501ee1b6c073879113de009422995bc804b0e442298a570f3e3b2c3d086dd0daa1b1c012962313ae00b4088897f121a044c08b80c911fe3d147a687511e91243652383dd03524ca2088c111020a043c7a88f551d4e3d247128f1c804b1e8434d8023004a296446c80af289e139c4bf890d07ba046c5234a59804a008c3cf80b3040a258c0d683dd08ca0c4c52384e714aa1b9437192b294af4a0488182b923d5295617987f493df1b7436a82dd2b6227bca9b80cd0a3e2232529c6212b7d282e86a8a0b137f0fa436e86d50d2a26fa505c077077a282a528c1532431293e5278a51051e494c8aa923f2c96496a528d313264e4af4b259192949f420c83b90112c96416a526d15503d248fa525ccc7210641dc833825b065e40440f4905a9493183c36f4a45aea60e4251bd243146e4b424a5c241287e252c8044a43865e0e4a520c2672b0528fe1be8e7f06fd28ee0218a3a85db26ac1768916947b4cacb094a3b851a1bba518c60f146128e6062854c946f00dc36f4a3584020da451a4a31806a28c20aec15f02ba0e4236fc28f0dbd28d61c8822f123d28c61488908890f02bc0d58486945f46fc1c94a2d862625f24ebc02913ad28ae30a8d2c8ba3124c26285d127e51d4635784930ea1029e33f80a709264dbc3574a2984ce34da513c02913a5289669281c31a1d288e6278c6f18d2423c6124a21989a079c63149d587ce0eac4ea4a1f815a00b250ed12f244a0ae49504a1b98de59a46274a19875a1dba419c39310650abe3a2816b06fa0cbc7004163855e17cc348816301990ab66c594f91ac9058e15782ad0bf6058c3a34a17a07a482c0aa8282942b31bc0f38c4e929708bc4a5943e84f709ec0164a1386de09dc1ac4a118d2a1a6c0df89bc82db1ce40b64a0f9b1233fc6c58d65294e355a505cd3716b635940a8894c941335940f38d8a940f115c2474a058a3612ba501c8f706f50ea647b94e083ab1a24a9b94fd2d8e0ea40d780130036008c0858caf0e7e07541eb814c940302b4b3149fd91ee0dfa493c36f124d27ee05682b293f3185c351490d87ce0f5c48649f78fae1d4a4cac0b70a09252e09f894a880b185c3cc87910809051e06a814682170f9c066810b132927d609c802c8f0b1e141dd49f3830a1b5c1d382ac93df54dc42695b101aa032239ec7e50e7a03324f5c6d72ca527868bf92f922124bd401c92fa93bf45fc97c92ff25ca4e54a39950893bb5b0ca75848e93b7514c3b9873b05110ea634883a893b3046c28249d58192044c22d45178a2e15324e8c6a10d3223da446c01b1119273e00184488e7b132c223873d0bfd0ea61d482ae939b1e4448a490d87ba243434a88f704dd272e209845e923f01bc14047938f26247a4e3c7e5138a1e4409b49c58d720b1413483eb13831a543f289bf8d361e444dec8f7019926ee0d183dc93732c8c5c28127185d26de8fc91d7063e44f24d8c73b070625a24d7c7e305f126b635c82c504d20fac3f48735019926a60aa8286934f03340aa88f7050d268e1b580cc93331a144cac785035d263e6578741035d145e28b8504931310dc3244983897635c24b9cb0915862bbcac18ae892e305649ee89092285251635c82c504d20fac34d86fa92770884560492787c21412491c56d1159247e3cd80cc922b132c222484f909e182c5a3490d87ba)) (q (ReplayFast.packedGroup 6 0x1a5421b93d10daa090439a876f0cf311c43bf9577141d0a6e21b8025202a4f44b97862304ba505402580130022331c45f833d05361e843c8894b2aee145c250457da626464c99381e9257913364b2860d051e495ca2f915485370094a0a8011202a004c311825d067a0cd445f8437019e0b74a9b86dd0db60054663824128461fcc3b9876d13b619e42fd86970d0e13341dd857d09be1bac67f829b1aad17fe30586de886f009466390150db6117c9e886dd282a012c00a86d50bfe17d421b8643099611c43c6877f29bd17fe2a0890d004a331c80a86db08be4f4436e862304ba505402586d5048217fc508824f06de09dc1c8835492cb41dc1479252921b009466390150db6117c9e886dd282a012c36a82410f421e4426589270bfd0c16922828f20d10c061808304920f3f9493948ff846603e22f6d243051a4b722e8c0970c0a1b5a1a8c17503ba077c022896285ef481483f82912645098e15c904a83b7433415d91d082bf0af415b90ea804b1a7c01240b3840202cc0af4125a48647a496e92d10c5e0a344864065819e076a012c3510c4204941f4806505ba00940ba80cf04c6107c00995370d2a532ca0688f709421dfc507426380ca033c1a88621024a0fa436e86d50db60b7401281750ba21a5450888f705ee09bc250847129fa1e34abb82630bda13ec93988ff07960f141e88bc091ff342412986d187922eba2f6c44b0c91098e13185410a8613ec939839303b117460ba822b118614040eb45cb87820f3c5e24351804a0b7436a8695024a05d434d88f704de0fa4238957709421dfc5078065004a1b6c16e86d50d2a04940ba869b11ee09bca7e83e908e255dc36e8a1108be0bdc58d826383a23094621829b1445093e11785370849074681d9085243e0aec4ff412583a208bc34a812500ca0b7401293d1019e03e448f82d1139d0746127812500ca1b7436d82dd18ba285c3df81d0849f00941c8869502ea1a6c39a81d1804a019416e86d504de53f409293d108e255dc4e7935b2b7a098a092c025024a56c42b18f3d1dfa0adc75341258a861b44092844b09f2009416e806503a21b7436a86db01ce5cec3df87810c920a0400e944b09f60d449a5824f1a120f04687424fa5a6419c8f4824f25b9094e1e083cf1759076688091e9057249fa0e8c1750d361b7436a81bf0bfe0dbcb9d41818d361a5436e86db0e6a1fcc3c684a0824b1b4403286d50db60b7401286c708be2c6c81e81810c8609bca7e812483031a6c34a86dd0daa05d412981bf0bfe033437b836f195e5b849a581d9185230ac60d83c12e61058e4c6929480cb1b7436a802502ea03dc07a80650d2a1a6c0e8816307d2172c47b83a904de12849cd878d2cb1058e032808f05ba25940e886950ba2019407a80f70dba1b5416e80250bda058cb7083ab13aa060437e45ed85ba56140e88065011e294c36d80250d8e04922e8c065011e1b7436a86db05ba00940ba86950d361cd4483878d05f2259406641d1832a019636e86d505ba00940ba81d10ba20fa447f90f700ca0e4c34a869b142223dc23885f5094209bcabb878d0efe0c3c9a585ec80cb23fc87b96710ba20fa403280f501ee1b7436a86db004a05d439d82f909362844137878d0efe06cc3b984850192384c0b594ef06d2100a47fc1d101ee019407a85d107d2142c36e86d5004a05d42a083930d2a1a6c47b84a108e209bc3c6877f08b2114c6e489948de31e2c2be46ed87d2057c01680c9022e0dfa2e8c2dd004a56142e896712a6e273a2e8c2dd2b0a00940e8838901ea03dc36e86d50db61b1c22c81252a6e53f405689d5282d049609288ff14ae18bc51d90bf238e0aec8f441d180ca03d407b86d5004a05d434a869b0dda0fa447b826f09421e343bf81d12ce243dc0d980c9046e0d6c1b2835883a31bb41f486950d3600940ba88f709421dfc3c686d508e20b7413794fd0dba284436d83130d8e039c17b88d908b2114c324927309ce1bc40e882f312e2174415b90ef025243a22e8d0bd218a43242e890c692e30aec15e91d51b3a473a378c9710de20d8c96992d724fe174496a4971a226447488b812921811bc64b886f105724a64094929292e34c3c986928f0ba24c2a376c2dd004a1bb44b8854112c925c6ad883911c723cf415d8efc8ddb0b74ac2869b0d2a019407b86dd0daa1b6c01282530dda59c487b89710722532c2a687270582565c1ad497182ea1c7439a87f30ede09bc3bf944b036608dc1ac46ed804a094c36e86d50db60b7404482810dda0e4422986490f7e5d22376c4530805094e34d86950dba1b540ba86fb037e17fc1c880cd0dee1bb41a9406581ee00940ba89710d361a5403280f70dba1b5416e802502ea094c1c98989008a16ac0ee88c328164d549cd8fdf29fa280c4e7c95302492626012866b8b56077a129c1492c9a077c102879d138611c41ac83670721019607b86dd0daa1b6c012817513121a5434d87350cd6094c0f6838907d2284423880652826077a129c1750112023446182530f3a562c238498982ea25c6043808b031a094a4b7d72f287d23068389305052247d217bc4332b79051e11593d12e5e033c07c82f7028d1c7e0679360804b1a7c01246598c1a230432c4425819e4f449ef89ce82b3066c38f40258f221a6c34a802502b225bc9e88425094125be34d86950f3e) (q (ReplayFast.packedGroup 6 0xd5c1eb83108293090c3df88f7026d034e65585a12cba2cba03fc54d09ce395a012c02503a9011e10c83f2804b009448685430db6011a032c7270725011e4a5853b004a0524012854100ca011c03f822727ea070c14d888f104e034c34f8b9d04ce0f341188ca284cf2e740e4817902a232d2118c3e90fca011c012823103461a7c50887432dea32fa069c0250a1d01fe01282dd19ee326459e807f0fb6087c26783f319de222c35880d310d20b341328267172a32e214dc025008e0ef411881c30afe230a032c02500ca052634f8cca80cb252c29488bf07260e44012823100ca1facabb83e9034628443a1847080cb22fc03f80650a9901fe16e802519ee326459e8cf1081e1f6c10f872d07e6223c44588dd125621a4ab98bbd08424994ade8cee80cb22fc1c9807f07220fa402383bd004a08c4032857d08be331c27c841509f60d641b382fd0be219240c581ae80cb4fd444788dd104e22fc0e1857f072601fc02383bd004a108422587e50d3e1c9c3d1878100ca052414d8ce482932cc458741338fca2842032c22b0292019203fc047077a00941188077081e070c099857f118601fc287c69f166d103e67b8b3d12aa33c203fd3f5111e209c0e187e113e201fcaa643ef8c42122420f877f0026159214dc1531e225adc2874133a7ea223c4138b352a96336203fc15303922e82023c6db008e00946068543004a011c6068025008e2c7403f8c191816087c1f6888f11ba2634099844b1396303a099c45f084255cc2948c1280ff009402385411819011e36d8133008e103c1578cc7053605bc16e80e720ce4b74968828f006e490c58d92d300b601fc40588a32b450a6e36d840f008e04cc16e86c701ce0fbc14d440f8db61744045808f008e04cc01282dd01ce440496e840f25a2331c02594cf0bd21a7c20f45d18db604cc023802522020b7407392dd081e4b446638049009611647ef440f807a1834b0988a3102602fcae680a324fe1a4c96a429b8266011c36380e70bc20a6a1f7c29b1636117c66382afa5ba47a41489066853740f466392dd25a2419c3068a36809717b48f440478db6012c45f82dd004a011c1328b1b2b7a0a6a023c2af02de011c099903b198e103ca0f42af8db622fc1c983130722012c0238133004a178481d8cc704b60abc197834519b217446648b350e5a054c3ed83ef2cfe253444789650caa0a3c43d925b22aa48fc3728ddc80971b6c02388bf0266012c22f8cc72076150c2bec45f198e0e441c9824f89f613e4939404b85ba04cc02388bf1636112c81d804b02de103c12e85e9049d103e81d825b065e0d142be8a4b12ca0a3c526925a8097012cb978393065e0b7458d8391055e557c224815d80225052025c2dd16365cbc1c883e9072600941188a45180e1efc41840478db622fc16e8025008e56f4025840f202a0572207c265053733846648c9519ae1f6c93293d307dd05760ca804b2ce222fc1c983130722011c099802504620b7436380e7053601244b8815d081d012e80a8459011a022445f819507260c4c1c883e9008e56f407a80f70266009411882dd0d8e039c14d94cf146a17cc06481ab1cb214a422c8077026600940258865091e13d4939429b8a32179c77991b9240e43048fe860d2c2600f43a888a323fe204c34995cd2391011e45f82dd004a2c6c034819508a6011c1c8920d1ca639bc14d95770fd61e3c066429b832a0e4c077839108a6565c2a68e010a2a0ccc14d85048dd706a43b045e185ba00942f045d1862640ec663825b065e293a099c13303ab009434f8c0e82671b6c09986eb0ba21c3c45c903d241608bc012823105ba247c0ea8161224a17a42f985f50d6a1d0c501826f1ef522e611788b92e5e4f12387c69f0ba2023c4b845d18d3e00942e8823105ba26fc4c445d18db617422f0c265163656f46648c95166a335c10f926527a60fb22e8c6eb02660094a0f920b04620602266c3e70ba104ce36d8132881f26042a687452d850d2601d840e827f23dc3244133899a1a7c0128c0f0dd604cc09f8cc705ba40f490582830c8a1e44250413f8d3e159a099c70f0dd60094118898d069226d4117896f027e04cc2f049b585ba00946648c0d192a33846598a411669247e81e920b019e247a1a4c69f131a117c9e8802505ba303c3758b1b131a40f41a482310fca068c3c887a10c461a542658927035d263634f89710d3e023c01280770a52012a4c4cc97199633b465a8a41166d1c3e36d86eb004a08c4387873712d11bae375894a92e3009466a494b804a243634f8cd482ab13fc0aa46eb8a86009411886eb117f1a7c01289b490631f9441895bc8dd726fc1c84679999259a466e44cd804a08c44df443799ba079c664429b8afe33240e18cdc80972cdc6728153166e25346654025804a188c12e94150096004c80a82dd2a6e033c21b92391a8a20bc34f8695086e009480a93d1282a004c16e95370dba004436a862304820a6c33c87bf11ee1cf4ade9623099a26a496992d524864b5c053927e899b0094663941500961b6c14d90150c46097419783450dd61a54120867911ee0e440b7857d0dba1efc3d180110f7610dc34f831318ba292c27084cc8cf3009480a862304ba033ca0a801305ba54dc6a2869f086e4f4436a867909411bae012862304ba4054067941500260b74a9b8d450d3e) (ReplayFast.packedGroup 6 0xa3c918468ba21e3fe414790d68cc3044c18841b3875606ca2ecc70d0bb21c1a2d6c61d2869163e2c787568afb052c4fa450ba5fa41bc14891f087e30c8c96b427184e227e21f6c2d32df10ec697f831d23e10db63438329927a0b1a17ec6b302210b8631d867085bf1fa417342978e1247a2149c6610d26109a139c93d095d014e80a8053026f0fac088ca5905bd014e02983930722044404c80f701ea43dcb3887272a52068c2a6874502d6032409b833f07b60f5c517879303663b7426b8504826f0e4404c80f72a5215340b587450726068c393802505c203d448381372d620b6c5088199a81212ca09bc527072205ac3a2839321ee59c451c96c121165c9c0d98907147d014e2958273077a04dc1c1873b06ba044404c853d0e92009417080f701ea43dcb3890d506da24bc3d087910d4a0b5c31b8a4f07ba12b410081a71abe0dfc37089b305d2189c024802d00a6066414981e712aa52145aa4293813200944aa812b1ad5066604c802505c20b1403b864f2e822d7410f819907da0fc4447885510ee381c125829705260ca44278a0284e714ac09b81110132009417080f52ce224bc1398945209d09ce0889671013200941708137125e1dc41c1873b01ee03d487b90d5076226cc17e8a5304e50bf6022850b1fca15f4433830e84e759c404c802505c2550486a83b12c4624bc295873b0a7a03dc07a90f70b5a1a2c16b8cd50e42384413982fc8e4300944ed468b8fc61c6c39d89af08e21dfc4ca43b18e76169c35088e30f821a2a09bc1110132009417080f52ce20e2409b81112ce20e243908099034643dc07a80f7004a0b8439c835921aa08dc7f282db0ede0ec42754a11928a39bc04c802505c203d4b389637274e17cc51f8f0c8ad315a42b7848e928b18dc85a492f89d60b4c3c089ae8b5b009491c81df0402069423885ad09d60b5c4d98eb2826f068c3f183d70f2213ac09b82da8e731f8ca258465026e033416d873907560562432cd6f0cae35b242bcb5d024e0e72425d44b0f450446088876900c91d3e2f88a1482230444739462586465c921dfc625240104463a786db02220b7c08885410e9e1b741c8884b067e50c41df84f70abd212e08885410e9e114c42586dd0daa0e444ab89bf12ae0d641b386491421212e36e86d50722255c13e8a108e9f04441734295852a195c42b892f13ed14662f9941d0e9d044608885190a820f6c1c94519811a02240ba80f70222258cb8c41118222009417080f701ea15041c8839303460db21b2c6170cce1bea088c453004a0d9417095410bde05d4046808901ee03d403b84590a82117429d8391072625145268359005a047c05680b1055603244328a5b10961464088484b804a01dc5e68bc3179254640f38b5686cb14a4012845306ca55041704365947614ec22e8459011a02240ba80f501ee15041c98a4d005a0e44425835906ca0d9c4a3898126c9212e1c983910d5a009403b811f14b6212a51dc459011a02240ba80f501ee15041c98a4d005a0e4401285a7091e02bc064836914760b8252dca452dfa2f243ef8dc68d171a2c0984a59804a0b82527d6db06ca0e8c0644a4d820a044c1ac4a4b949644840e490ae9497072c0e29198948b5bf44f88b4894831e543c6898894770b1413489d103462604b588b1505b528dea2c84b2943f18dcaf7494586ca044c50f80c890972514708884b22560aec94f436d90760db41b580c9109a0b6a23ac43308ea06ba0fcc20103f10bf66318c6518be12e4510411382260bf2412cbcb104a4a72014c029037d1ad635a8648946b1f2c3de877294533034670865719bd289e8c191f706364ada345c27d080511fe345847e944730ac0f38c34942f34640f38d0c9417168461686571a35280e31782788d1f1f8c3b9468b8d161a3a4a5c94b27aa2c1c25d8db493ff347c69384b91a4905ee0bd82212db927ce61c961293df30d461884b9186d276e03b853d0a562c4c4eb970b16ba0e74ba0864f024e0f346f1817a93af218476986bf058d273e4d78388937b0be44d449b5826220ec0ba47198e3204c24acc9590d251fce3f187f2931f1f8c3d1498d91ee11c24c4c3e91379260e98c9129038a46924c0c1a308e125c618c89f892cb17cc2f5867092b355049bd49559ada079c6d4494b960a36cc25e8dc28537069414d49459996079c674420b8bea082a060c60f01810e761ce8be2923f24f425a490d97e22fa425c8bee9187188424495be917f2fc432b8bf291730bec1db87bf147d21a630f879509361a8a425cd612102195c86f45c593a2068c41d440f86463bca1dfc5e7008a02442078ac52cdd07e60fc81d6816b1a8405a4259864209620ffc29103fd094e12983be82931edc0a442538796094a2dec6951289148e1f585c482c305842de407180e2148a418c69b0d2a00944ab81ae82ab09940aa470f804a0b7a341c03715510f8e1f18dcc81fb0f8c07e40f3807e03ca18cc68306311bb6147884a8d6305d4461465595de260c6ba45f1ab3a31ba2f6c321064646122f3c013278d178621390608aaf004c2ab45d19646313c6398c6b170a1ccc617457dacde1bb2287ca0304860dda267cdbb1aea5b145b642e585ca1532207d6d512b10bf608b80c885bb37146b096691af10b364ec8358856b08845ab429b815a0ad2133c98f019908c635c864083ab)))) (q (q (ReplayFast.packedGroup 6 0x42aa55bd07d204d2ad69d693992c252ace1e38c0895634c3c4be9200955f0f4412983c51781260e4c1848e8a1b004c2864983a81202c434995692a1600b421a954083d707ac4c14aad8d120b42555d17725b6071c8804207840e436a554c6892dc253f206ec0dd019928de51b887695434be497f92e51d32442244bcb7d180a0f24614430b861a0c2c08b940c8bdb17b455088968da3094c68286d1193d2a9e05c8ca2954b440c4be90be85b30b64b6342358b3608d42b2415f82be058a551ccab03ce327a550c2bd056e439a2f6d0c9239a0aec9004297852e17b48fc83252279178e3db85e28d0300f43404a9f8f2e14121f8d2ff07e247c254ed34f25b52a6e4cc83b89533440c094910a952f47a409492d895275a2c972430982260c22548c049009a4264818828d2081244e32b8912951f4f64a1482da951b46449028327264929f61f4836709351bc642984b10d7e111a200c0670801038e2598b1b01c5037e06f893d10a500e699c91a7267644ac01c933283d729f40f542f38de20bcc90a860b24252a2e06f84b487cf0f9c1844a898c865482543c63f1da5100e20189b49507183c41c4a819b1636346c78d6518ba00ac6c24a7f81da5a3a53ec1c9039642c253dc43308bd1b3e3eb86ce82cb17d4830816481c712c425780e3211129e628a942894ef080c0fd81d694eb02acb11498795aa319425f8c628d8b1b1406640df81be261a538c06b096903ee07d844894d74d246c64a69896a037c2b249518f722542531c11308c928ee2c08b6b1b7255b46e04a359aca0f345ee49f189ce0cc437f49bfa6ca0d622afc7b70abd14ce82188d8887710ec16042e18c2e0b82298c5310a660e4a362c1550d8918e631c847092271f5c48989f693234d6c142898892a70b0c9f24855837e1e8a3e5c1c522650ece1da83b30f6a3bda378c2f30c26183c99840298f8200a2377d6eb2ae51a46148907a8d170bdc902957f2621008661e8b2b1912315c0a880208c4b033c9bf45e180fa27c2166c3590a0a178416645e38f7e1f1c3e582668b371a1c2f144d1aa824d6c43b43bf8702014a1d6c87726b63a82182c4cb035d0736902913f038e430209dc3bf0c4a4884192914481bb1a441d681cd08c9030e06e85450185037634f80dd0db604ec804903d0ddd037606180dd0452509c91689908277030c06e813b07b62642103c5cb1a962f42092c1b10de1037606e86db0d3e049206ec6db0d3e1a2c81e8025026e04449ff80c30a6e1ae43f286db004a255c22f862308de507ca0a8695060a509c06e801309d60f5c3c082070e71049601286c70249131e51d8c0c824b303c383812489830aecae6430591ee5352054c0a909a1037606e82da8273146c39c40c3860a1b6c06180250d8e130409c853b15e5130636d83050186009434588550b3e4ffa182c6db018600943638305027214ec56a43058d8e030c36d8a69207a11bca0a80130d160c142e0870f058a166c535870d0816227c44d88e9118a131c26080ed0922403c31381c70a9e1612493c53b18b9215629d80c2888714ac221418183021c6c51a40c3818600944ab813703011df6429827301c6111a3b1cba5159212ec5cf4707970a02e456b4125824a443a061c02512ae030c36a86dd0e0e188c09b941500261d8c2a68b950db61a7c377973f290221544a947638a9a1a24159878104cd1c1e06180250d8e1b6c81e8ad5027304e453446ef804a1b1c534813915ad02ce1bc837711ee082434380b2827304e409280ed20d238c481c41259ff2440c01b812521ad04e683980ed221d030e06181370db6117c36e86d5004a255c09c941f207a1e843c886950d3626fc34f82670e7231cc5918c6f18d6249c08f956c846b02ac0644139818604dc36d845f0dba1b5401289570f421e4434a869b137e20ec1ed84cb04ce1d1c088823527b2249c16d8139109a000c3b141258c5e1bba061c6db08be1b7436a86c70186507c81e81250e0e0442061c6c70db604dc22f86dd0daa1a5408882c514c61c1c81e8305282a11bc386801314de20c4321847104de0acc06147078d3e1df46278b85079e303a061d4dd0e0e1a2c18282bb0142102c451881317ce030c8c04a6f84ee0dbc1aa46efa21e1bbc8814a6ba5ce4c148388a6b249929b637a878d099620c2535c60d0dd9298e96e92d10c1a298a3bec0250d2a1a6c34f874f086621543be84b294d35cfc97e92e5249638c488446498fb21eca085c6490215299e6748ce309762b82532c4dd2a45298e96e90670dda490a4cbc4f7132d2986972897d23e1297e8f691c723e246dc05391ee94bb4b9c4be91f483ab07541ad4723a5d241a414891ea8e271c4c39181ae94b731bc6278b8518da16047d24a59a0ea0c9c8074a4f86a657641ad4953a65a254c81c4a4da5a255fc8f44a3b95aa02e45c14a39822228be06c88fe92374e9c48d43b187624ac2508c83105cd16262c48c6294070cdc9f449db93b63fe24fac413082a57724edd10f052242fa4cacb3d16722cfa4aad65519a1251616181ae925f23dc1be491b972a1104a77864306f9241eb1596cf05b521de361885490cf03b456a485581ca0b6a427c2cf02210c1618292e88fd3188cb154757859e246a39cc0cd09961d1a390c11105ce036416d42e3aa820b8a386c0370082403a384cb630cae2d92383d28b2092) (q (ReplayFast.packedGroup 6 0x53423642718a8209c215ac02508ba25944fc8039075e009415a845d0cea59c43ad824d026e11a4238877f0c4d1d2e05786268b5311c424742b588ba03d412684b4844f089c6ba821f16d9089e11382b483fb07f471c8ea71a923bf224ac03906260a5c9a5874b0b5255c212dd1b723f247b48f5841d0c225892104c47107e907e625784b5041208d20fbc03b2699020e01a808283c70c7cb1841ad82ea188c3449415002613ac44b86b9035a1cd413741ad8c461a2412d8cc7283e0d141979415002613ac44b83eb004a00a436d86b90f060c4c0ba86dd05a20b3c0fc869f04de0e9451b88f70bc607dc1c880b702de4ffc0d695292902447c85881e3224d07e60fc8495034a22e41c8489785ce507ca0a801309d60cbc1d2820303ee3682144ce6b14e20a2225ecd8d15e612f46c2486d802a007404a484b90960d62435c5150581013684b804d200121961c88a1906210a0e1b5828284c7398455b82bd04c5215e62c81c319111fe63db8e468f9b58e46c84205904a2f0c4b382048f3713ec22f47938c36107a3b0cd19176234347218d1686db0db435142938526141238bc039004a215a378c039004a34946878d27168a1b2469046918d2233b236bc22b0dad1bae279845e8daf033c0eb46c58f321e4434c82668d2300e40128ce919d62cdc66586c919c90bfe01182ff09d508161028691178e0f045e9469187920f3c6a643a384a605cc1d186d08bd300e401289948ae734ec5af815b16a115164d995df0f9914e64fd82da8a4b080cb839476888f132c22342ada69627bc15643a7874e3602291cac11721133686f9709143508be057822f10d50f4651a8d128333066426843c78a6658b21e2c897078a2acc5bd43c382ea2a6a1d3cd7b0972360a156c3532696288a117c573090908166668b9f078633020cbc7990f2220ec16b86c4826b0b5c4d1408f8bc6149201ccaf7026e03d401c808f0dae065c38b40d7941e335206ad31b0d224802043c08717360f34664408ba82e20ba043c3cb07a22f3a01ccadb007205d4043820901aa035c09a80f5287d021e803808b0072063456d94150dfa401c04594150a8600e40ba8087099a06342a2853f0a5a2b6c1178025026e1b5c156853902ea0444aa08205052e187c3fc879514824e6c34c9651268d0ab609b8025061219d41568a272e4205cc51442ad8cea282c36892dc840b19d43278a0b0da24c6a056c9d906a900e6056803901ea06a609b86d6830700940d440ad95b625bc01c80ac828717a412e40ad8306148a01cc0cf202a2b6c15680cf011608141018201045e044416282690dd624b44dd8727105200e408b879b0f2602b42dc837114c500e60a1852d007220a43b08504855b033c1ee81110dd60b14134425784ae0ab21d1ccbb078e2e6213dc58119b507a621182db10ee5c120d6d123216e44dc0f490fc83534f7cb28413d90ca288208cc119027906161ee83a7035206b41d1827b22b505ce55786d0827b02bc2b78172807308bc56d8039030a023c0458087027a13cc4bf819782ce274a0c2c13d032e13cca76403995e2023c5298af1083200e4045825e8073138c27d8af10a8a14b4279853f011e022c0438adb09f208bc07a813700720d6c43684cd034617141ab835b0f32298a01cc0f5004a023c1d7808713ae122437881851416193c01c418581ea061411781370192023c0458087052e25740b384cd07b9257614b957b02de009407385bf0f8e1f04843895d29aa5bec56c8acf959e318a4ebc08f0912275a578c22f15b65cbc0cbc4fb032d1e1e09b80c883670b1408840ad815a06ca2bad56928120acc3c38574942f477c50b435f86be364a432caf103ce219257bc22f15d32ba407c4af19b56195c6d44adb95b62ba606c811095b708bc84949478c4258aa246c48d14a51d86ae187608a47148c0884761848e418411784dd128e1d8256cd1f5256a4c148c091411d9d1bae0d686ea959f31842c08b829597209c46e94b1284255ca1f3c4ed07cd29b62768a6d043a2bc2149d06105264eba536c4ed07ce2d624bac4b3022124ee2f9827d2abe0acc4ba4665807a3fba09fc69b0d2a04fc099445babbe26ccb67874710750f9e112893a860b0f9c22d41d3826e126c182417195a630c425d8c3480531504014414d83a60532014c2e70daa00a430f8957026e1b7436d86650d2a29b4520817108bd1996393802887ff0ffc81840298a8600a41c94165826e099a014c029077e06541c840298a861b6c22f86d5026e1a7c34d86950fca255c1c888f7131204cc4e0826f08e21dfc9a880290cca05941c8850504b60cc41bf93550a76081c81d874e958f06540294abb90ee044209cc6850272126a54ac3e10e711d0e34c871288531d0c21443c587a20f145bf4a7ba5d60c7495545b78b6216d42db8dca8ccb199453d46818d02584a08ec2db023a16e2219c433123d2a168c9913f22c24044856860f14fd29965ea83c71a9d1a369bf856482670fa4099443b8d7e10ea2c9c59314c90b6634682d8913b091444e4a5592ae009454a49e392ae0094542478992ae00944f147018e0229522e3c6350b8d1aa612387888d4f1a9c35488fa95632aec88e43f187e22ac2560cc870b02322a55fd4bd0efe51fc2754abba5320ae490441db886a2a2a0b1c64708bd057e0af81db02c52ae655581cb0392) (ReplayFast.packedGroup 6 0x1c820c2c0250bde0612068c5a11956034465341858a76065c0c28089011a116407b811104fa0b1480a90872b0e090c073829506a2073c0d582070d321a842478a41035e0944b8b80af092a1b420e7c1d9039d0a56121857f0f3a11c44e8837106a64d2c51241cfa20249fc71092d083571814a0641978a76065c04482870c8a17d414080f50a321344a21818501ee421cac38243011a01dc01295df08e202d42478351090e0324a068495029e115452786d103b206aa0cbc089050e00944fa4185830a0224140875709a20094ac38197050d06ae0d583b1154506ae01285e9129a25520c2c08d011203d407b82432b0e04440d5818506ea421c41d41ab811a022401290150a7604441de854101ee421cac38265048603d403b83d707b620ec2e287290e8a0dd41b880c9148e06ac2cd811f0966133428881cf0c020b720e7c039004a2f2414a8a45099e073c6df451197e20a545f941858192258c0c24455850e17d433041978c8a17cc0cb444d8a76322a1dfcc5918ae314411089668633223405442838f7e1edc0aa8282825b29a446c40198db2185c0128957025a0b0c00c867283eb00e4029928483e700cc193816f852234d2074c3bf2839027e36491e7013e4904964816f259e183c14681f501d2419401a805921fe03b4a4586df10021b1c43981f30cf9024e034844f01250a9e31084890d4507d6074816f259e4b240fa92c5013e490403080e70c5e1b248f3828d0c1e419401a80810dbe33d4400880b0d9621cc48595352c02056c79741f583ea0a9c96141f5813e490436491e7259203a40fa9064854f00e427d80ef0d92479c8ba803f01ce027c920816f259e18bc146906500b209d6040880110e606cc13a423981da28aa0fac239145505be04f924103ea419402c86c923ce0a2c964816f25861854af8823981da43fa0b7c4fb02dd07d63e2816f83ea08e4832816f2586113431d8602847307d422a86db05c105be04f92410d92479c1458b1912fa05bc95c83130ee21f3a0fac6db258a07d496192b90ee256ca0fac6c923ce45d404f9241257207d41458ac720c907d601f86150822226443980eb8366107205dc6db0c2e0c640e0409f813e4b3c31e811105ae3cdc0e0826b08d1027e95c90ff0d92479c0749065052200d43078111059e49f416b82c51e6e3ce479a85af057207dc41f88471082216440887f1054e176c32d86c7013e4b149ad836b107611c495f92cd03963f1405d40e9958e4ae204fc67b107e1fbc01a823900b635dc46687dd2c3e56a407580e90fae1cb40a9809f12324b0204fc8df03ea027c288420f8c1e0a44107867a8fbb183c148805b01051f6639d868e8f9f0e4c95c45af814602842d792c6812b025401c80968b5f16bc93e47c5856a581a364c6c925711ece23783548d93507c19e92bf21fe1b2415d941524fa1d4e00981ac8d93507c19e92bf068645d436492cf21fe071479b8753004a0894b6c89708ea743fc3a98cc700522b7a3a9cac720ca03b496446c9a83e0cf495f8ac720ca43fc66392c30c1a505400981ad24fa0aec050855d259106b60d695368d4f00e4029455181ea1542332c0af13d5144e133844689db266444e86a90775135620889390cc9128e36485a088c713b41f943fb87265acc1c841f18f8e1f3c434895081a700ec77781f681a32cbc11087d90b821d244f689e90a0e1cb40a983fb195a1d4cb3680d30a2650e4b1f948312ee23bc30586e3117a07c408180330c5a1fbc46786a711f6587c26a846301a2128a3a9c4bf09722b746518ca50ea6195c602475381b61cb411087d9270a17dc3a98077084224c478c973511ea08944c58ca887f7328429d8cab0a82150c2948ca7165e16840128add07f6327a3d6c2b925151d8e3de87c50f4514e610181a50a711c663f286190f1a1a5436986f5128917360f095692a61154e13284ff04861c620b6c2f902d914de01c82e683df07bc58780390ec62b22112c1ef161e150c5cd41ef9736154c5d282250a822ea429b8ba103de1ecc012843120a907be2a08ba916f6154c5d287d904421734478892b03de2e9c32b89f70f5a52720f7c553174a15045d487d904421734479881516f60094564807d03de53da29bcb7b0aa62e943ec82210a6e520cb1f865700fa22e229bcb7b0aa62e943ec82250f6600945d38657097214da3d9cac90aa62e943b1c4bf173a1a7c5d346c3843e235a2a9c53b173514de2fb8b9f08421dda112cb9b1292089429b80390a921d8c5d28b9f12ba2b2229bc5370aa50896587853b044a24b45d44225974a08945d386b70f662e7a112cb9b0d862b2425f895d04491b0e11080250a822e9c5d48b7b0cae14a45d08553208a520a2a9cba10b6a1a9424886b70d862e9c5c983e50a762e943ee893f097e2e74564803901b62c3c2a08ba916f61cb432b92a5299217dc49889290842237c47e97352ab2154c5d1493f974e25243968225159200e4587966d11e22dec495865713ed08965cf86c317261adc5d387d7044a383c49f8b7a92bb08944b293b70a8625745874965902a23cc70747b3804a2b243ec87b312bb01f45bd49498a822ea2496c54117350fee1fd93f491732e9c0128ac8912f36a40e18d6c8f071a1c748446d88da1f749f5446d99121f5c6454179844225240bc431986321bea15ac025056a1154170414d820a))) (q (ReplayFast.packedGroup 6 0x41c497792fb01fe18448118059062e501c7f6849907c505668bc90ab2302358c6d1414d952e4b7a089c1130209048e09b83e08227003c9e8805d0826123c0898617004a15044a996d10f02502439041158c221c2a089c26b04ca13fc012854112a5017602e85a7020b0094138405d801e1bac012805d0b3a1e840828541014e05d42d3852909ee50a4084862313860a5c37885a0821300941b64105814e150413284ff007203ac4c0839281d700e41b58390814f169c0078025014e03ac34489f90dd503ae012805d0f4205d407588bb0e4103ae053800f0dd502a639081a30725029e05380a909ee11443d080a70b3a003c2a085290072009405fd41f207a0a5c059cc33163e30d461b84a3185502a63d085a7004a068c0548996814f1e842d38025011a068c05389810a52150427b854506ce0d64054c6232c561c82053c0252b621c82046c0391ce501762d389b2801f00e40298459001e0ad402e845325e1022615e83151de5017e01d82b92b990176007901500ba114c8f6405d801e02a402e84532559017602e828d001e405405480f701ea022404680a712fa0c5418e813700be114c97940a788a64b8202fc31300721e743cf8351093a5c8202ec00f030a114c923400f830a405400791b7056a493c307924b1dae435c27f8421015203dc07a8089011a039c0538167016602fc92480a3092603ac92296091086226444d87ef26ea2314482846b098a130c02e805f0d965bba075c02502b102ce91e924b236e493c86b8421004a039c91880a105720304310824701665c2c9248493069232dc1758942818346dc91882b90142493c3078112814f06140079015236e0ad492790d701ce029cba89230814f061400790d7202a46dc054923d249613fc21080f701ea022404680bf2e1649242498c11057a490c3cf9251063a25f4128400f884240540c280f701ea022404682b5001e442471c8711014e02fc88386af115e1ff407540a78152405400782b5030a1c4485f90f1004a029c060831d0f3e4442060c00f056a40540c2871108b22a92053d0e121e244041cb82b7032d003e2109015015203dc07a8089011a0ad403b80a7256e475c146800f1e3a039c05f975124e9003e146803b2562018411d83f9084200e407392af2e16028c3a886af09261b2c45788a9164a204c424800f118e22d405e89170246130c235858102f5029e21090150152061407b80f50112023415a8025014e04dc05f8159084200e405780c1132629849a3879f0761030601d806104760fe4060960925d221e497180a30d5e22bc3fe884905da003a060c03b1132228c3f7887310924eb4357850725ee0a342f2891713560af4189831b06ba4b540a6917c815f47c48f5803d015d02fe344824501621a4ca048959005a550424581152c79029e030823b202a061415a802501ce030408280a10356029c0fa80bf051a47bc3cf91f90c16091c43c854b0542042489e84e723e5091e34382a6817f40540c282b501ce47dc05f845925d107d608280e7056a061480a81ab014e07d48fb92f705725a3c6078489069d07d6060810501ce0ad40c290150356029c050863504760fe4210975123de1e7c8fc860b0dca07d424482dd022600f4b09825b11320a7c47d41f5a02a03dc60784590f321e8452b85d3007a171c63741aba5fa47c44c99750820b03042108105202a471c15a928b051a04dc0c280f701ea02240468459238e00e40738a5705920dd44be835d0a0e0c4c18d814d22bd041680a91c7056a4a2c146860f250e07dc41f8c0f2afe1fbc94086af091207d2060d01501ee03d4044808d056a039c0ba81ab238e3bf4945927f057a0c541468349018202740e2802d020a457a0d5d015030a0ad407381ab25ba47a402597508357028480a8185056a039c15d83970356116443c803d13e607f62eb86cc83570aec0548185004a065e0cb83b51811044e4f9887905b902a622980a8815f47dc8f691b723de18342ad40a9856a00e480a81850356264c22c80af011a091c04480f501ee04dc089802d01625c2c05480770a8214ec294831906e61ba409b8247005a02a40a78039004a2d24872860102222f2452296fd05a60aac08f894d08e225fc2e541ab807203dc0578137011a091c04480f5022600b4054814f01625c2c03b802503562c8c2a0853b18e65c24aa18c6e835702bc09b808d048e022407a80f7022600b405884590dd1056631084132c5502be0c28089011a116415a803905d240540fe824701ee03d407381ab022600b414a830910f200e407a80f7202a0ad417481fd01ce06ac0898247005a0a54184809d017e297c8fb91ed236e02bc306862d00c2584c44c87ef10e64eb4283815906ba06cc13c40bf807a58244518813110602fa22ac28d24610c261238113005a0ad401c80e705ba0b241ae83750a0e056430280af061228b452f437585ba0dd48fb91ed236e183455a4375869e5824b4787a685bb4ba48f5975125010b2616491f723da46dc30689ab2c0a584a164c34f2c125a3c44c923110ba4a0a14ac711217e441487090d72206029cb049107113202bc3f78873275a26ac283835d02b1094622c924483fb47c4925899325da442497e92870c1e00ec03080a105724d3442d883f10820b243f788730fe24eb44d584b72bea528443f86ce8357482c0fe41978f82) (q (ReplayFast.packedGroup 6 0x59ca01ac60f032e00240fb919f006a0ae42f7916881d357c400386828013083c80f802500121b6c8d891a905220a3c8a6918522ba507c663884f21724dc4014916901da0aec56f4009a17203a48a686db23621b1c004915d0c5e06dc0f44009841e407c8d480ed0db646c4074914d004a1b1c427886715a2331ca0f9169233a117c18982bb0c1a584c0db95f126b6465444c85dd00120d74b05810c81d31b6c8d8820f203e1b1c0cb91a901da28c48cf864701d1083e012918503ea531a041c11105ae18f416282691d2e02ea01ac29100b600d4041934d27562334107821d107e1f5caeb949284a30b9c01c8053230907de32391a901d307dc07491b083ef3a5c36d826b277a0a1423440e984a201cc74b81f705220a1c1429185203e1eec074836303ea328441d8dd084a30ae4215916883ef183c0fb884710222284b09919d04a208fe8d1823f0c5603b480f42518c42090c0df8687048e1b744c8406388c208fc8ae8461202a45340e791b1051a07d4128809500d2018c281919e84a340548a690b9039e46c414681f5181a0af48ca846100921e84247423fa34607d480a914d00ce038c04a897b0026467cb1490b9092645a415c8cd683eb07d422c919c83eb003c2038029230907a6663919c839f1b6c15a82e6832f00d48d4915d051e18bc02c90b901da09d20c2c60f10a2228449c417b82aa0a220acc0ed0bfd0476a8d848e81f703ec2a6411b844a4f3467440fb91621aa45ca400da6ea1fbc02d8493001a10b2036c42310ee01b40f440d1847e576a05fc2e702221ae416d40b1953a450452e40518e061b8445d402d895e0b642584021805a003c01c802500ba01d4aef89b312a2150405880d1004214ec35880cf058e14a4a4a906101f613ec4a38261061601440fa80be81f7003c01c850501f6117a068c039072502c6058832f066201742a08951005a00e401283910ed60bec39086892c5650244fd86210a5252544df40b18162150401685290a761a42058c05d2e4e2544012802d136605d400780cf15d207ec06887770212214c21a862306b615f405881d9281a081a068c00f0222033c02e97270a7614a44a88075004a0344b84810f06b640f4a14879a821f0094aef800f198e1fa4547845e81a34b5c8848207057a50343f491f080a32a740af80d08043003c03a80210a7614a4311802d004a091c02e854100721ac4067810f0a0a0a4c028906103c24ebc05f85bb0605043e273850d0d1900b620986a10b4e123c010c05d00ea15040ba800f0072009412386870d4653c40a380cf0a52117c210802126a20944a1480730f464dfcaae84770faa04746fb96290afa503401c802501ce044416281ab039e2abc1e28253104a2f3453286570bee2cca010c00f004a1a1c35185292e5e01743b189510abe00b4830955d021e00843d182770f02512c4e48f7a8043009434386a300ba01d400782470a5200b4830955d021e047c08e972f02ea051ca78854112a200e43ea811b125e40f439080211306052c0598a9d0a4605642c0822517022c345c483cb033d056662a8b8b16521ccc63f411b80722b12016c00f004a1a1c3518075048e117cb9780cf02ea051ca78805d0a8200e4073854f27861dfc2bc84dd08f206bc2738439005a0144521802f02ea24bc186811b06260e540cb815902f6102c44f88e9030a4b6c9269071260a0a3c60a4251801e009450686a30c8e272a105c6230f6609720fac4fb049e0a5c240411daa7e4d92089c039004a0efc5904105820a003c29480750a821e643c8805d007200949e8972f02261f1c0d1941f023a117c2658425050a08ac1be903d02220f7431b8a1f05a60eec00d85cd0c4e174208ec6212dad044e00793d1020a14a42a087990f220174012883b0226090c0aa811d0c42104c27d8cc71366116c38f837109da0d5c1ee411d8226090c00793d11076041429480750a8214ec3c8805d08be4d6c21588e500e61cfc4e883711e320424373862306260d5c0a5811f09ce19b40fa820b023a276c34882b91d9604a4944420b823a475c8fc86e50e0107d6007803903ea47d46378a3b170907d64be811d94ae1a42089c00f27a220ecb9781050a5201d42a087990a761e4402e802501ce044c22f84cb084a08ac3908111058a04742828e1b140640f41bb8747107a02cc4d081f514f628ac83a831d20b107d68f585d52049047654a837707424184a04857a8227009420989470e4104163cc8039004a15041c883e9020a188420b841309f6138c35196cf2c5629f424d811101d60472082c541007201741c883e90a521e643c8800f2e5e04441c980d9026a068c1eb833f05b6301c282868928120acca4a872a816700e401280b2817f0d6c05f407580ba044c3db87b50f721ef43f187990fce01d408241ab8da203fe0ec80d080eb003cb9780cf0826123c01c8175028e2c4c30b864b004a039c9de866f0416044439086290c7614a41629541016213ac03a85b72a1624041ca83b7147e153c26e84e705d221940f0802d062600bc07f8197832e45e48c0840b180206120cbc17b0816228c44f888711d2061496d910d038607141e941859572161a0bdd2e722062ae42c388eb1042204c17740ff82b203fc97292e725c22ae45fc8bd717fa125c81a40ff88162264451889f0fde21cc41088e90b06493496d9307221a) (ReplayFast.packedGroup 6 0x10c462e408fae12286c1de811280eb05b40748111059e0b4c1f5811d00720914a7886a100ea02cc2a686c5011e10ec05880dd0416044e1a982ac81bb0444167803929e205b4059854d01622e54047807505a60b0421f886b087617d42d3824507d61a84362868902d603a408e80dd0f6a044c00a811705fe505424a89ef1445044e188858b05560eac20d8900816300e4a78816d0166153408882cf00ea0b4c04782c10a3a03a421d811310d6169c12283eb0d421b14344846d01922c4c14c839107260fccaaf82fb0626224c44582e9066227eca04820511ea22049bf8809073a36641af8c4707363122047c2450d1200e4a7886a1016605ac0b6854d023a06fc44e84d90dfe023c6018390811f00e4088816d059e53c4059854d023a0fac2d386a1113a136412281bf0d1205ac16986c50a0e023cb3887250aea0254a09804904b6277a047c039022205b416794f1016615345ca86a1113a136412281bf0b4e0fac16986c500ea03a4064811d0d12033cb978579011e02c4a8d8445091e004466384fb092a08fa058c199058e2de4244941f159e02c2059c16d01d2044416782d307d6047400781730166029c067819b820a157a059d4f107d620ec010820b06a64d2c1569261016505ce0078039048a0e441c9972f13a21714010837e80eb05b408e807482db03a408882d307d6032408e803901ce1a2414c82450fc605b40b994f10d420d2c58986fb0fe6033431d86670eea1e043bb85bf040a044cb348b8d19122efc624417381d2257a0b6c0e902220b3c16983eb01921dbc3b8875f0f021e3ca04816d058e0fd4266416d89d6006ca0486a108060b1c58a844b088503a608882cf05a60fac064811d01d205b4a0484eb0026008ca0a81e10fc6066c3c7879103fa1dc44bc903b1986072c11281730706212c6be820683fb047408883eb05a60b3c07481e103361e440b684eb0026505406480390d12091481e89f906ca53c41708b130eee0814ba641e1822205b42758013282a502407482cf05a60fac34481e1207a185c4fc866f0cea18e450341e183c20444064816d00722c4c1f582d3059e5024163820509d6004ca0a8023003603a408e824507220e4c0fe903b0f221e8419f832d107617144768e010e7e251ca6f41fda8121a24122861713f219d44c68a0683c304440748a2e82db03a408880d911fe047408883eb05a60b3c074878102da066e344824508d21dbc81e86230fe505b608e816d00eb01d433a416d8072044407480cf07f60b3c16983eb019204743448245207a188ca0f8cc708de5acc1eb8b79074a06bcb9f816d08e20704010854d08760e720b6c16b0bc62a2422f40e982220b4c1f580390d12003cb3880f721ee13ac3c080e90f421e64500883b07ea15440cd816d110903a601c800f022259c427590f7202a03dc56382b5059e0b4c06c83eb0192047411b817f03fa15440cd9417012a0124074826113aa078454f42618fb220ca074c7e701d20dcc4ea41fd823a405401c800f022259c42758ac701920fac07b90f7046e1e0415a82cf05a606c44c9825b29e207f41fa425b801e036401c8197058e12d451b84890916263c40b4237848a119c1a983ab046d094e27385750c4d094623493bc847f27841ce81c195722aac88681c5230105ae2f187350a990326344822b01920a6ca7e923907b213dca0540c98b5608fc06c80392b6252ac115811d0d1207043c88a01019205ac082854d05a626ba11fc0d9007256c411586890b56070450083d9019213ac18c851f05a620ea0e0c22b0d12551208ec1c1001e1e7c30f80390d120914b1582d12b621c6c3ce878d0f2a083c44e84cb123e047416982670e810476158947f09f20472107d5b10dea1bcc1698aa883831a24122820f2b621e343ca82c30ada0702107c20f0c3e1c6c3ca878d2c5656c401c8689048a1bd40668267113a190c4e58740841f0b4c08841fd93860a5c68941f78fce14bc45241f5826e25c2032c03900ea1d9c03241e98c42091c19441978072014c04b40efa19e474c15d8b60818b1a840df8266812f065c2958097032e00940079651007203bc1f4816b0e8a246c06296c1001e00e42a8874b13b903be007807701dd06de40988a32c1105a63d691f681df00946cc803916ba5d045e4821f07e6223c413951d187634fc69e802b1a71025e0078197009200e404b800f032e06dc01c80ef0a565b0a04bc169012d06de0078025032e594420c9651070a1a642f141ad8e2e193a0cbc00f00720094ba0807716ba087c3e694b1104e223c25293f51b51043657180b9176103a63f384710ba5020e30e840880c718340744009a17200248c240358f321e441ed83d705ce26ec23489528013002401a91b1283e21c40099015203e46a40768063233a00dc997832f26e206b404f9169072e028415d81fd0d0500d60049015203e46a40768063233a00dc31195a31146204c8c2941f282a406c9b88013035a13048b44009801209448a69185203e020c8d880352171020e0048063233a1854041915d00b20a2c7e295f080c7018c22b918500c600240f24063821a407c0fa810d203e294c8d4819700c6468a0cbc009048d0436004810d048e468a086d1b1198e4534086867b108e20440cb90b908c208fc8d4410da362331c8a6819721720ae44279168801b028c01880ed001a))))) (q (q (q (ReplayFast.packedGroup 6 0x8c432b82370f42197211bd0f708ce0cdc1a6831323ae56548fc423181ce28f426285c10922065a0dbc2b50e22039c03a91f710f200f49458169036e5732104d609082218348fb41ef8546454a023c7df008d058e012803916590516020882a822f0a3c7134113822607240e3911a82271f2c991410f83320442078c6e528d102eeaa0811081630864b06408b8392071489a404f8d4e0b9a002c005009e0cf419783450686505480a80b1198e004407880290116043c36d8113022e02ec15d82251a520aec0508cbd072e1b24831905d0c161a0208bd04d20ae19dc823410f868a0cbc19e804f000a02c466390150686505400880f105cd022e6638343068a0cbc19e804f000a40540589415002203c4a1981b5005204dc17386d508e21eec05f82030116420c83b82a120b503c609b802503461b5c39087bb01e22604a1940f1822603c4238810e8227420c83b867720b5043e8268ff520ae411c49b905281e3089415d80bb9ffa3fdc33b9004800b001419e83430cd5001666380f10052009400282412bbe068c09b80bb004a188c088824113660424294810e81e30014311833d048202c407894150022044caef96cf026e1c843dd89810262099a089c2e701e30cf40588005198e0cbc1a28313004a1b6ca1e93ff105e444c88e90f304c2446a002c69f198e5054008833d016201dc311804f065e0d141a1824105ce068c08993d10e42044408b845f26b6191c1ae800514f211240788699035d03c62fd87f90189001603b845f0c46068c0198313048212cc40c84750dc203c40a294690392071452580052269051618986c91056292c87a820924ed03c601983130f8603c495d92bd04b61b22078c10128d20bd40e38875262203c49924113998e188c17381a304820cbc19e80b1287a5054009801100ee0d143908111022612cc26895410d0e24ec03681af26a213640b64113822228bc0d193d1007250f4089838312761a6417281ae822700e41c88163134a542a027c33d065e0d141a18313001208fc089838700a602c40279193216e45cc80e91670062051415d91a104fe19fc8d68237101a22645a691af03de13a48cd41ef8062009a027c113070e014c3a48345068600241978313009e40347f786e5198e404c01e93c0809f044c1a2834300120cbc02790a90dca331c3a4800906264ec4857404f868a0d0c004860b067a044c058838700a60e0c3a48145282a00440278111058a0eb40b1802905ce380c36386ed03de08c4a3884d4846318a43168287088a45620f7d1870576458a0b1c137004a068c39082870f7616a4aef41458062044c0f7862302260e0c3a4823f068a0d0c004833d065e0904a0a80b10222058c26880130626588ca85848b084e0514417916d2c92461a0b1c1370d0e0e1c0298029004a068c37d81630e4107be24485410419044e19e9415009e02c409b82310052009401c81a30e420e44089836b1301044ea0a804f046200a41a19015067a1b5c11f845f0c46068c197811300720094058834500120c4c120872102222ba41c8827d145e084c1ae8271091e1a1c0d786e104ea2f0c0f786110fe907be857919722c6292c15d81ee84eb45b4002918684e304443118113004a002412089b30212043c53c82050a0e463c269916c84630cf480a834304e21b5c13881b506860cf411f9015282a013c0588345001208c4808901d1fde404c805860b04ed08c613881b506860cf411f9415009e02c41a2800904ea08c485b919b22ce184413bc0a105761a02118c343067a08fca0a804f01620cbc0088271036a09d469481df026e08c413b917122ca0aecae54231a152429c1cb8aeb1882356c03e828f0cae2d4c8528d59070208c43dd847084ef0d0c19e823f282a013c058832f04e206d413a8d2901da2b7c57583c115d909d68569161230e464c8c680a10c1a03b4421427186860cbc19e823f202a188ca0a804f01620d141388275212905668569193231a05648aa427580120c4c089882f22da40448c38261232509c609b8271287a09d401281a3130203ac3904275a7fe20bc856427180120c4c13393ff215e3fbc8548261216d099e01281a30d460fd434382c715010986372825b8c1a082a122c1a30e4108fe36d87710c3a19d4b6894352b6600a403a8720846f216443786e50551083e034844f0129082e38594572b45082615d822483170fa43a2818a801b016c0064201801e3c620fed0e5004a299a0fbc79f041d03461fe80d080bb1e7402e416d8e7e5c6a00fc01f02d9024e024809283c329b42e083e680eb009403a41db809e2a420cdc93d0ef906161a389f082e7090c4c8416d8022076a09ec595157d047630f8a40822f185c09b826b286a4fbc2344113804a01d4a1e40e9828e03d40cb93590f82165a06ec707181d032603a82e68167446c86c91131ff643040c2867c81631d4ca0a408f80720e2203ac0c902220b4c074816d00ea023ca95803900a602c406783fa816300e45899409058e5c241028a1a811f01d4074808f18b9029e09e92fc811f023c08e868900422804082408f82da0444167811d0072023c5ca837706f20804a95854d014e066a047c07502da03a408882d307d6023c4d995df04121efc0fb8c5c811f01d43f480e9023a023c058934b06a630ba058c11102da01d44d995df01d20b4c1f5883b0e8e) (q (ReplayFast.packedGroup 6 0x15fc063820317560f94183855526fe2fb2111c37d0e922e1445f8bf1070e2fac39689f7126622545e88223094a0dfc56643878a522f721bfc039162d0df65ee854117e50de639a829e86eb4544984428da47a0a3495b43738d7a1b04162826912450dbe01c839307121cec176436d8c6a43ea1b3c32d12210d962d3859d290100fe01f83271a690cce01c833310050d7e3c080cf07710d6628d830286af18641448670867305549e5429b86e21914143801d05350cde3cf879d09fa077a198c72101760442195c2c504d21aca169c2d32dd90c661c4827d0e410c363c6879506620c32000c0011a3903f600080fc860f000441b42f180021fea09ad4810d3e365a05dc135072101a636a806901760bc2057c567015d0bc60348959004a255c3438791062a120c53a801b05a202fa087c41f018501a634d802512ae1a1c17687350f22059418a87a126b60c6429984ab00d2516405f40698f421e4434d802512ae1a1c176873502ca0c5418c85332ad2043a00cc669004a381a000c01900d2000200cc01905e2139419542f1803213d4a5788d311ce0e7c2d985b12966158216ec2bd0642385a034c4fd00330c1c00c864d073e00f42cc832b09c20d642b0401980320c1c2d98457089616341788deb1156235427d80012716138c195401980d20064183839f07321934308833880d30064183839f073201a4279856080d316cc2d883570b9d006618385b50b621a1c1cf80690c9a1884123848911860fbc106841f0fca169429a80110026005c00c85652c4616342c886b705220b740b293bb190101a61af858d06b215843c787970f4205d44c2803d0d0e18241788365108a227c39795a30a6a16943118bff00d20cda1b2c8d51cca1384195435f8d0e0d642b0848b0db627e21acc5b30b62358c3d84357916e23544748e650b0a0cac0e384ef00010cee0e58680815702ac19d4355a07a009403a8245848a507a1a9c22b15d10d4627585ec815f02bc43c4091809202421a7c22b001e2ba217dc0cd0efe0bea037c06f05a100368bd917f001a45f21a6c98906090d2600d86f901c10d1e15c8934863b1c2c30586132452433c8a5855924490c6e91181c7228d04360868346813f26dc18e80090636027a18ec31d133d0d1e5718d0d1a36307468a43459d960c9c125d15f045f0ae48554137a9e24252060cc5b03ce322a05cd6470e0902be2039015158e030480a8ac7045e114c4c980af017222643f7924f25e23fb4357849125ee1f2453a81372c4502e656390151b461c42057c111045e40545638711007a1834208889926ea114c20395410a86179cb1180af051a491c924849327e62bfc671923101720af412584eb17d2012c1ea8d1e845f405456380990aae044411789932a8214fc107422f8a5a063420388611da62a1c1a285f30c8625d424284ab035208bc2b787950a090d164308ed30be625d42b584ab035104de0d485e6816f04dc05b40c5826e0312128c13704a10d0e09b9368867b04dc4f54035826e00d219dc1370cc90cde09b8512866304dc38c4019826e00620fcc13703f10cbe09b8446826b04dc09a4139826e04e218cc13715290c5609b89c0846b04dc11a430d826e254a185c13714c50c2609b8a6e860704dc39c42ff826e26d217dc13708fd0bd609b89bc85df04dc43442ed826e20ea175c13714250ba609b89cc85cb04dc20242dd826e1cf216cc13712290b4609b89a8859304dc3ac42c3826e1dba160c1370df501be09b806e856304dc41a40b5826e02d2156c1371349000e09b8002855704dc26542a9826e12b2153c13709410a8e09b849e853f04dc2384187826e061a14dc13708c90a6609b840c852b04dc1b74293826e0cea144c137058504c609b8130819b04dc066427f85ae2fea13ccacd17e62fa43248bee84ef01147ef800f286109d625f966884cf04dc4d34173a6a205ca12dcb1b21121dda10bc13708d1083eb288025290107de6e28b6d2aa6350a0f2c21704322d5c01c8aee82b3054c3f096c8812b0124107400586b200141aa402daa821a4c016403b82b2404401d825b22ed00ee0fb81592022405489f90ad007607948c9860f04ce0a348aa8067012a004c0249629230e458420888a3102620b402f427189262bd466b80b917bd099e13390ad02b2404480a913f03ca464c07380752ea24582133c1f7215a5b6426341f7a2ee056480881f704b7116412d41f782b240448569015227e07948c98c5d19aa0a3408882b922aa0b3c8b04159a15a056489f823f22ed05660f291930522092403b918d150a07dc004918d01da07948c98267052209c48c5800d231203240f280310d8e10ac0ac427180ea122456b41f7a31a03b40f2919304ce1884148860f049200c403b8a8503ee4624484800d0d8e091c8c541f7826e1e340fb879509962272133c1e523260a44307824900ee461c8c680ed047257c48aa8a8500b610ac8c441e583ca099c8bb41e588ae1b6c0f2917684cf35fc12dc25b047e44fa12dd187005201d48b080e72c12228c409805f2159021e0438ca11a1a0f3c5d8423f800a507a11bc00f2e5d08c64f3935c84131834b0940b78406069c05b40c1807203020dbc2db10ee42d2060c00f056a039c43c89930e2200f40db860d0412228c44f889b1026243c462807501820a348e380a12b9a210c15d81b50096) (ReplayFast.packedGroup 6 0x20e440e9133108a21f201bd34502de46ba01ad39103e6044a005c44b0c42107c2b3802709f6138c10684f9006a4cfc911933d009a46ac305803700164c7a01bc4e3006a44b422584fb235613e499f820d24460c9c2b38621083e0134013933d1d8e211c40f8845121e182c00a933701da483c980926d244646ac193831d12421b8472e92ca801744b441c800b04b203b499b40358896159c01384fb09c6083427c8035226242cc865912f1ffe182c1938291221600f401b911700a3072403e403789c6112c27d90b3041a432c88584f922620c9c01b844b09c613ec859820d2196009c89784f92262159c7ff8ec7108a243c490403da16606d40ef8dd7020200de87c832d1a2500d62258621083e004c2b3802709f6138c10684f9006a48948d693412132071c193807d03be4ce438f80ed15c22b9450e83d509d500d601a84f90896083427184fb0ace4d1462e8291244e451c18d83ff23e64d6c9eb835d23c20c7c07840358896188420f80130ace009c27d84e3041a13e480c90312136071c193860f00fa077c3c895230aca424401a897b03b500d66eb80d302020ae482f964720a100b6a2c95692b8e14942bb40278896186c31d87930ce60044295959e801b273c1c94007826616f41c84001a2fe42ac003800d230603b4000917908ae1b6c123917d0146331c89e861b006210248a980590516522c402880f0c56017c05e82bd22be45dc03a962b027a1e8409b8af92302160457d400d804e00048bc80ed00621884663800d227a45f41488a3114921a1c3c4917b22a64d6c32388f70445009e00091790d8e0034123917c801b00048bc8cc7227a0a4430780ed08c229fc006915f00ea112c56a4001804e403c00091830c1a00b449c889f121e42ac01a91770f3e507c19a800922d61b941898114806b00048c1860d004e403c49c88a310261c340768035051e454c42784c122bd00d630680632b760aec8a9884f22bd00b689e90ab004e403c0009183052255fc4be82bd22ee1e7c14c4001804e403c00086c7006a44f4855802d0472457c2f79152806b000436390ab007a507c01a9177057600da01ec027201e42ac07680010d8e04441628e21006f03248af4001800242aa003c027201d00060009183004e403c076800722be1b6c016913d283e00d40889177058a0aec710402d8142185415c855c800f009c80780ed0002460c2038007227a28acb04803722a6228c8bb863d10260af4044840f0c5645ac004873122f9001e013900f01da00048c184070c3a213c12e887122a6030c009805902ee0fb48bd802d0c6a1d448be94090d26546c16281b10f16085c16586750cde002414486110faa24e451e8317113217043f78873085e501c0ad956d04620e9a000c0270412228c409803d1cee403c02880ed0002454c148913d109e457cae6941f05760c4c9b89177066a09848b540018c1a03b451e820911361fc4451880b0cbe522c042800700aa015c0bc8221108606f40004051a01e1c3408b4027804e073c0284027831202440139015227a213c8af90ab05720244033856722f23bcc14b811d013d0246088827f0312024c36e884f22be405489e82d52156024480a913d109e457c85582b904fe024c0128189230610048bc820919aa07bc45188490129024613287f70d3e187c12180910d0e229c0a4843305f5024615c917f004a019c8be87af14ce02942a4809122f101be3c8806e812706248c1884f22be405489e81b905ce003c04941b98f1a019c3ca82f483130ad4a3a86db29a64ef413582d705be0be2052c2b9014a338c42f8493068e06e48bd411d8f321e44168833906e20b5c1764095831245fc15c86150142157480781670d0e122c08e8009012a22643d8411d8c3e052408e82d7045b1e343ca80cc823b2fec08e958483df42ac8be80a510be06cc1a340a58c2a2284b094051a02a07bc0284027909e457c8559015014a002489e91830c1e08b404a880d1132017c01380e722f211642004095a302405489e82b90142019c1219375012a45e419d91770d421a643cc879104ce0b5c19c4095891202548bf917d2bf245ea116d015227a0ae427991791de61e8414b4093a1560ae4514405180a2457c0499179202a44f4117957e80a3024c8bc9015227a01448bb957f057a42aa028c84f22a6405489e809322f22ab4426897d00ea01443cf809f067a591a049c4590496405489e83af2306183c8bf88c3215645f415c82bd22be45dc03a8aad109a10048a9809322f600b435782710fde08b44818d970d8e2582049c1a90125092e22c8c0c80a344f48bf96092afe22643f7887308a645ec357841d22fa0b14349824a806f1b6c3cf800922f2185401b8411113e243c1a281670516454c3c893bd04a21d240284345a2f20df43cf82492afe0d144be437d8db61e7c1249179109e454c14586172c561e8458a897d060f0e8404f42bf8dba01a214cc249057e0a6407690aa85a7579c249896d11510a6612482bf052200243098297013e0c4c855968f22be0e8427582d300461e6414c41778c7605da021c03d006e010c7f842bf94b2409213cc0750bd9088e3108247037e0a9a10ec6b90fca10a4099407d97ba0afc58b837d070e2fac1118025159a2e1403e821d2962208c46d95590992209c4788e150842054c3a4853b17de09e432893db0a12))) (q (ReplayFast.packedGroup 6 0x23d464e8b67002a1a6c34a80290fca0444284845302e6030a069c53b16b500f601e820e8147083c3bb8a6a806b1b5436d87d1054d005601f8035002a1b1c52a86d50146034c18a856281a700d434a8cc70d8e295436d8621001213ec06987bf037e1e043c786b5128203ae0f581df0bda0892069c0a3006a1b5431086dd0d8e295434a89890ac60052051c4fb002a14ec01a86db198e1b5406980ed0dfa03ac3ce80a281db1b1c52a831501da142c4c989c72b0903b61de8a1a81a7005429d80350db6331c31080d3077a213c4c98a1a81a71b6c3638a550d2a1b7436a86fd01a60b3c4c991f122124b5c15e8c0e81471e7c19b80a281d717b409d8ca2802b1884adf820d006a1b6c00a803f0a163172045c1df0145005600a80eb0c42107c008820d276a56fc01a86d5004a044407687bf07de0a7c25981df011601f499681eb0a7e5202076c6db004a0a9c3dd80bf040629dc1dc82072076317200ac0eb0c42107c00a8013041a4ed401a86c714aa1b74344953709d61e0410e89ad07161c9c279884a81d7188420f8013006a1b1c52a86dd0daa1e4415380eb0d1213ac4c4873507ae0e2a075c621083e004401a8791054e1eec1de820d2b7e1b6c279803f207e009405f8a1b03f653fa01ac03505ce267431096cf128e1c8407880ed0072577c0df8cc709f6094428584f905861dac07582ec81e3003c52940ef81d60bba076c2e7133a26cc0f4811101b200e46638c71181e313c6348b230d56087c07682792e12317400788fe81db0ef43d0871507ea5c22069d4fd2a6e2aa43c08023069903262a9868e80871cdc33186b48063010c71790290062430a05ec7e30696033205ac777032d029634382bf0d45028e0f5807c813f29ac756948081270ae422a8916809f2c6c32084b480972d8407782b7057a43b200bc017202a024a00bcac7002e012c80a83f101460264073802512a216fa025c017158e013c24790150096027c96b80a38072261c2c495410e1d027e00b90150096318c30f81750132039c07a8075013e065caa08473123e308c63093f718823134a538a4c813f4454900931b2ea24a42027cc5d0282012a00bc0a309f613e422c9015002e01d4027829706b607646504017a02a028c04f8459091a13ec0ef84f9002e0a5c1ad810d1941028e22c848d09f6077c27c8025202a005c14b835b15562ec204fc459118625d204ac1971b2d024e563804a81230a5405a408b83be50cc03e40898dba1b5436d962902160aca042d207239247f48ff82d3204d018e36a813280b3169c03184f30f421e7404285ab0b3a164427b84e10112188c02c820f2cee2a82031c08500c5022627b8997052e021c3b040858b56022404287a10f3a017c34f84e10116265c3d081750d2a1a6c3c782a711ee1b540c08797202a11bc663830906b2117a045d41f09ee000414b807d038a053427992d081131e843ce805f221e022404584e12215022e18991110c161b8c04590bf09e64054881820b1ff1022e1899111049204a41ad8501220502263d0879d22024444a0f90bf064613cc2708a98810b1e843ce869f004a13cc27085ab27fe4444880910322161b8c27b8001064a051202fc6db00be018e02e82e680bf169c3cb878f0512185c33982170da65b3a02cc9b32bbe1e840ba96cf0d460a7c3438a050335015e01c8b5a80ab1cec17787d880a303f43f6404d871a000201fc4fb09e600d4016803d041e149c29f853d004a02641078a3316b64cb403e8d8f1aca361ca1b8a50807b00d427984e300121adc25a820326fe00d40048ead0d6e04b2016c03509e6138c004802d27b63ab435b820326fe04b2016c4e309e60f1c00484f909c613ec279803508b2115c29d85410a8600b408886b903fa009414e85f1198e078432a960d111e21ec01e803f03be057c3b582970dfa120201fc265004a1f9435c83bd0f220bb44e280bb02aa20c437b81f712e6291c04f84bb1a3d00f60128957007900b620b802512ae00b42f8941502221ae4167803d827e0e4481e402d9d5a14240164035801200f401a82e3129500f601a84f309f613e4004803d08b2115c20a8541019e00fc3bb804d198e00e408880d9120e04143b5404d882a105c38f890d2e12000412f88c1038e276a01fc4f309f600f422c80350012091cb85803f0e3e243401c8b490002049c0d189fe807f00d401e8009048e5c2c20a84e309f25c240b387c10a8200e42b1839302da0bf201ec0350012083c123970a806f033c2bc4035aa560024171853b0979005e22c94c680173504118400989e6112c310841f0022005c0058008804f2c6c661400b8f221e64197851b054e26cc0e940098016112c310841f0026083427d8567268a009c27184f9006a00dc01e80090c260c8c3d585df124a34d4424872f1fde0a4485b40098012022c0818321025e2074422803f009a03cc16e854f0aca455a026d005052244da01fc3212af2245c15e9136807b13e4225820d09f6009c2b3800b09c600d401b81df007600f488e81c700f900f6013844b041a00fc157903b26b6108c127852d0a560e4a01bc1df006e073403e403780a2428c0e5807c806b077c310841f041a013401a90cd240a45240e2807c806b00d454683210646002201ad345006a0bdc69a9324806b00d40049343226a040c5414035a68a184c01b8103006a) (q (ReplayFast.packedGroup 6 0x28e2031c33f06821412030c21503c9007e00e801e80ab25443e940518d320312022c79f020901062fd8138802f4054563805508a61164007845d00c6044436a8509002e063402282770bce13c42dc84f70082094c057404180aa018c00b853b031a09dc36a8111008a003c27885b90d12179c15984530a12003c22c818d09ee179c27395690c4e1d3a00bc0550a8601540078017202a018c03b8ac708b21b7422981110a1201042f380510a76024484a85f080a31a24159854102fe03040288c3115a630ac60280cb0fb60d84ab0817116fa168c4934051860e0a5a020c05508a6018c00b901502221424007845d08b22b1c2a0853b0a52150c020884f012242540f08655053a1f6c23180d3111e224c56588f51b762c0464e8dae8083015400785430a7607842298063002e405422e845905e62b1c057800110f21a5c34e804108222264451884910de21cc80a800110f201041fb837509e2179c08882c50d8e255c03380bf0e22031c04991f7236e471c8f6823b0c5e02841b6806100a21962033c00106ea1b7436a82b301120e540bf88f703c60c14033409380820c9c049968a8123000497f91f10e0a2a4a031c0fb00ab073c56390150092009402a8063212a02ba033c28d23ad018e0248057804a425462e40558092015403386dd00ae1e3c168405782220b14134827d00c5015602480250132044416a81a90daa2b1c36e8017080206440c6886d202a14142fe95410246174c29680b709be046409285710ad20a6c107807d105255ec078910880930b9c02483f5158e0162024c2e700ea0444563901500ae01244c98877032d0126563805900aa0b9c01c8fdf0092019c84382772ce204441628269158e005c048876d0179024601c854d0a0a5a7428a894e80ab0b9c04b80391fbe0124033908704ee2b1c80a80172bbe0164a0e80550a2e0bb413c8090812f00e47ef804901ee019c843827701ea01d40888ac7002e02d40cb935b0bfa01b44bd88b10d0e084428288190ad5015e17380750072005c04b80671fbe09dc843804900ae02d40cb8c5d0bfa2064282405785ce00e400b8075012e09dc87b9671158e4054abd80ab0fb255ec2a68a231162015c1ad40ab84ee4054a0e85f503aa288a04bc2e702222b1c3908877115a025c05340938126040a04ac2e5049a1d6c1764091852e0d6c505930923ee4ba4b458000802f005c048879d07ea5452048c53b002f02ac56387950f1a005c22e8356802f05043cf83370f3a02ac048861f09f202e408880fb2ce20264393807501ea21dc48382db036e0254313801706e6264cb4e9569078903ee00782e6817314dc055c0910db61a7c05c81950a86050405540b98d3e009436d809109f2026480a8029015e0cdc27e872713720002048c0910a86024401c80b8812309fc27a87950f3e1e340488101054603ea081d2e9221e05a47794101801e09dc27c802903be04040e0807c820309fc27c861f091e1a1c0a4822c81f71e34033879505a20ce40aa879f0f3a187c05c8025007207c405d948d01f502e6033878d0f2a0b440aa879f02ea187c04c94c7142217ec37983a8815702bc62e4057877a02e43aa40478d3602acb118abb0d0e1a6c05584850efe588c2758057018613cc02340ab804a004c055810e80af06c40d480e52d8e02941dc4047804a03f201bc57f007a1a7c2e08057034605f40cb80470e9200e43bf969d006d035e01c839080af1dfc4ab8d9709b6163c350893c808f068c0be8385055a366201ec101004a17042bf80d702062f746b28d8d00ae1dfc10785c3008e223c46e810d03461c9c3bb8421022a047c01e84c909ae56346c3403d807a141208ac0d70b82083c080857f0b86040c3bf8057004a2f746b2810d03460b1c23e87770e4e3634023888f104e29cc7888d8709ae10f401e857d0a09043668983d1094e049c0cf80771b0e042e26b8036820704042bf85c1041e035c0d3810d0eee1f042c980db021611f45398102821b035c2e0820f0afe040406d810b08fa069c1a1877f26be164c29085f90205042e42987c1292d040e11582a91e31040606b85c1041e15fc53580fd8efe1adc69780fd08f61f9406689570e26190c46884b481fb1f9403487a281af36242e085c30b0201f406b8a6b18ba083c35b8af314e600f46b280fd03f608a425a802b0bc249a408f815102a634dc6c38515031622cc38988ca81fb1f9435b869b0d2a07e408880f382e628da06bc20f01b608ac06b822b00ae166c91c8235023e053c1188d6481af214c25984b10c7e59e412a80d681e32a9c57240c1889a306407985c101e232340608b91043603f42bf852318e652fc4b38c7c81fb1704078846d191a03045c8821b01fa23e42e440fd912a57fc62d40f398e603045c88c4b18320f240788c8d13ca169c62d886311262224633841301e6181c63e84b9133503ce06085c1190e148c3d48461091d03060608c8d01e31a7c63940c18d8e0b9c07885c1018103c60128c8d0972319c1008c7c80572d6c29d8b3701a62dbc5ab8b6d00562b0c078807d079e09d2015c227005614a45b4402b966e2d5c0698b6f005601f41e7854116e21cb42548b2281e32d5c06994ab16da2b0c3d28b6e80572d5ca55854116e208045b680d316de2d9c0158b2281db0c043c240d396b62d5c0698b6d0fc2009456193f51126) (ReplayFast.packedGroup 6 0x20249359741073a2d74042894d0522044a01ac78d059100ce012800b00ea0444007803906320e4c044801102ea0b0c295853d0d0a01b4160877f010e1a840518256801f00e40298353006608fc008800b049a044416b803900a6003c81d8637004a40fcba0839d079e0062007c6370d4a044406c803900a6003a019c11101b200e402988fe801f0094007800b189a2e0ca7988ff24d50046022800b007201d401280110c421e643c880412b6a00d2008c7a1001600e40298ae9008a009403a872106de0cfc1a0823304260ef428280330bfa0044bb287770d56359cb348d94808b0ef4005803900a601d401286a5011226ec0888637019e2ba451780ed04260cac350820f002100ce00e80330072044406c86a7041e484403a80cf0f321e443508041137603b4195404182220b1413480bd066100d639082f5066100ce00e823f02221a9c03a86372a8221dc26893d706d60bb4014c11100ea3c6431b943d105e550417088770c8e01b40148033009600d401e8d8a806b0b1413494c500a22b3c57387e3020d00ce66a8cdd044a531413d402982be0bdc6064011aeca04acaab40058d361a541bc40038072255c11f87e50d3e1a6c34a86db0052000c1de80690f221e8429f8975026a1b5450d903f02aa099c41880110246107c03140038fca1b6c0148381047e063c08886d505d620c4001954103321e041554003847e1f9434f86db0052063c00183810daa0bac418811100660b540aa878d0f0200140c9830a806700e4019853f026a022a019c039006640fc06e8807222900ce01c836480531a5434d869f0fca00e44ab81110daa00cc01480350efe03ccaa040358d2a1a6c34f823f000600e44ab811100661dfc3c0853f074604d406a8a5a806708744d6838a805300a418a838a8007000c019818f045200d41ed81d6806b1b6c36a81110d2a1a6c01c8957008204fc01a87350715010616a818680671a7c001823f0a7e063c01c81a1034a069c2cd809f0fca0cdc36a80332736285a019c3db0702001417583108007044436e86d50d361a540b98539006608a400182e905b21e3c448403381ca061a015c28100d6013a014c69b0d2a1cd4176400f85ce3164007853b18c9003e644800f171e4374a1596690b0231c464280330efe00ac3c4802911c61c6c3f18541069602543b94033801e2e3c2c08c850fc200ac0b18039006630dc4648393094e000403b84e70c4900ce0078b8f0b02321400580368057003c5c7857f0b3a322460b942a801f1e246388147001e0ad40244029805214ac64140298072014c0b18153005200ac44788e1104e00cc9ae94e3023e30fc1c188c90a7a215c2bf871e806700a444788271116058c0a9803900a6087c1ef80e718ca151c64481e71e22070ca58811f006615fc02d8081100a1c7c4638b8f098a06ec24c82f080572254014d3f50a7a3222010c21f0dde583200fc5eb0bf61a1c139401d801600a2006c50b08125d5a005c065001e002c209845f00ea009400686470c7e1c82006c00f0016033c11b80650826117c2948541001a01d401c8425045601743508699008a0f0c0ba8713037e06bc010855f0dfe143c27380ad0746013496892df05424aa2005c00b004a007c032800f08be187c00680750f1a577c4d9896b05de1e0c35196cf05461e543cf832900e2239428d804106ee1124393801d06be0c3a00fc4f900170094294800d0a8225ac02e83f51366577c0078075007201f4067972f00ce1ac4a06802116260dec00f86230212024c3ea82050d6214a401c802525ae440496d8b49121a5bf40e3800a803f4d2c52781aa801b017403e809112a2007c350800f00ca01d40128721001a4d444e5400d804a01f4048895100ea1c84088855f003e1a643508175047e00e405e800d0722025c13e8185035d007e03a8025011a068c390807500ca02441a7807d011e02a40468021000a13ec273814b01560fd435689b1034605d4007823f004a039c0578491003e096c04d866d005502be032809100fa0234010800509f614a400796a68157023c0328075015202344d881a3004a00e43cb8330815300e4739800f00fa05d401295df037e14a40478065136218843c783f50efe1e043e0834f047e01d4073845f02222a3c248809b0057046c0ab85ed0096098c0158657052220943a691fa8137057c103868a811f0094aef807d02ea019403a808f01ae068c04d81bf0c42003c012845f26b61c8204dc09100ba263a04bc039004a1dac05440918f3e05d43c687950ed202440aa8743004a03ba048c7690f3e1e743c68795001e01d401c8025012207c419840918ed21e7c0ba83330c3e00e434c8727071e5cbc4fe406580ca025c048809b0f2a1e3414480252791026e03e8075001e033ca06809700ba1ac41d1803907ea026c14b85410a5203fa04bc1a30c2e025c33382170f7e0bfa04bc1a300ea00949de8720812705d442a409188ae114400780cf00ea00e4012805d00fa0fd4358940d09fa14344a884e70eee4dfc313820725ae4024010934b13fd01f600780cf0089019e02c855e80c3005c22f402b807200940ba857f00fa01846278c7103e20f3c015803b00ce31bc2c096a518da31a43bf85290966007c471847d0afa1742015c02518e21f7c03e83cf007200ac0e38127295225f488940898072014c1a94067801e)))) (q (q (ReplayFast.packedGroup 5 0x6e001942702c2206c114806e802b002422f8056801300944ab80030d361a7c3f286950012005435b8017018601cc9a88266802b1a7c0048003002a005c06140158d3623949a882a680271a7c00a40118a7a083c34f820f070a000c1a581ec801f5504015400d8006185c0064007807a50aa002c7650db609b41864003801e0b9c0028111000612cc3f580130d3e01a2001c011158e000c36a8111001e255c003801d0036004456380030daa004c007895700860c541c8401d800a004c00887eb158e000c00d801d05d211040148292803b14ac1b385308037004400287eb158e000c36a80130f2200b2009c6db000a52ac0098011002e000c427823f0d3e003c00d932d04c5006e34f800f000a1fac00986d50022005c001802d109e0894701878f286637dc1d993ff105e3fea009c0050b3e1a7c0078017000a1fac4ab801b0026188427c800900a9004e008869f001e08fc009401b8022005c11f869f001e13cc009d3ff12f2201c0d980b2802314ec002c01b0d3e008c00880050daa004c36e823f004e2b1c81f884f005a00c400e84fb0f2203aa018c011141100b606682c301760a0a011c011142a00440118a20800b13dc002402986920442002c0130dba08fc013800f12ae1a5434d87a10f1e1b541538005131205941c782eb0606005c375816a8027150c00940278db61dc40fa80230ce90046008801d005a0044011c4130039004600d869f0021006e00782e68023003c53586db0021004e00794c7000500460078a6b041e1adc34d869518ba08fc4ab94c7000605ac14f82a704de0bb407e877b0022004c1598565013e12cc07187af004e080c0fd81dd03a2046a008ca6b041e1adc3f2869b0d2a31744ab801100462a2c06f817328b2330c0e8803d19d1004662e820f0566159404f84b301c60744674803d004d003e008800f053e009403a800f00721edc3df82c30661004600580890072014c007802500ea1c8400d839100624e9c93783630cea00cc008823f00521ab42f6882f01aa3032018c02500ea002c00787210072006c1c8823f002200c40128075001e1c8401c801b07220da408880d904661e1c02980ce806301fc2a6908b0ed5006e00782c3004a003c03a800b0e4200cc1c1935b002208fc29e8031050e006c01a80a30f020d4421b4035802200cc3df81750f6a00c435082b08063009403a800b001e1c8413580350072014c11f8011011200cc1c1935b0a5614f43a48313022205d431495df01c21ffc3bb803b059a37dc273857d013a00c441780410096098c55881ff0bb247f48ec9203123a016c0684041803219e201dc24709f6138c41785730076) (q (ReplayFast.packedGroup 4 0x278c6b68007112e00f401b80e91a360f345f240079ada00346d489e32856001c01b80e91a362f9401c8b630efe164400b81590216367a015c5410ef1008e70d8003002e016438f8e1b0c460904011941f000601641fa87990f22188c00580390482068c3bb82c705561a1c05282c100a21532011c00300b20fd43cc87910016003401c820f0d32008c0d18165017a1532011c023000100a61fb80e7014208f40908842804f01d4a064023801a00940d6400d8006003200ec01d0e3a528a00ec0670d1d004e00b8352801b002c00b801d0046303400680132e7d008e03a8025000a19d404a861700be006a00ec01d00ea00941228013804a004c011800b0105004e0888017004a16b40058a2f0025008e08882d700461edc3df815d05e9008e16b80c912d2050a00fd10f00ea05a200ec0750e0900360058025001a142a00dc0030abe25440ba87e302621dcc31e872080130024173401580064b72009c0a700131b6c00a80090026018200ac69f002a14fc00d802527fe000c0128099265a3fe200dc59f002b0054004820f0d6e009404f812d12ae007c001869b0fca1dfc00d80cd008e05aa00dc0092a8200944ab801f0d6e1a6c3bf898902f5005600b80130db6002422f86dd0006030c01280150a16507c23791090d3e4ffc00d932d20dd) (ReplayFast.packedGroup 3 0xe42a6800f26b60a1428d82ed055e20bcb7a8086801f005c0078723003218dc3bb4019807254ac2a68507004a001c00b800d1b32195c83992f123ee582444c87ef2b4e18cc3188912801f00e4a95854d004a001c00684e30062395c00780191b32195c00f4031801a00fc244897a805b1aec35f89228043000c833400785ce35b40108da9000e00b455e8cdf0eba50aa016c00d002e00844f181470456060a010c59d0fce523457e853d1b5a52ac5f28d6d0a7e02c4447892b11ba209c4458b630432001c6d2819d2dfe0f7c2938d9f02a61b0c399802129620a9495282f100f2032c4ad40079f8a2bf4a95800d1b52))) (q (ReplayFast.packedGroup 2 0x2c935400180260002003c22b002e03e2000c0170002003c003903c801f090c0058001001a00ac008802d0eed001e011801c8003000400b83548003005c0078023198e5054005807508de033c0178001004e20bc0128007002e00e48808021002a49fc9688da30ca61c2444c807b0051003e00580172a56) (q (ReplayFast.packedGroup 1 0x19d2000c00b2a56001c0008c62800f001c01280012a5600340058c5d24d6003c626811128565314567400f8002201c003c007000254ac006802501b6) (ReplayFast.packedGroup 0 0x48003000201640028025001601d404a86170036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38209 : (runProg 6 (evenMask 217) (s38209,get4 s38209 0) p38209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h70 h84 h86 h88 h96 h104 h106 h108 h118 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38209 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z6727 u70 70),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4290 u86 86),(R Z7241 u104 104),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5190,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z5990,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3589,Z6836,(R Z164 u36 36)⟩,⟨(R Z964 u84 84),(R Z4574 u36 36),(R Z7424 u28 28),(R Z964 u84 84)⟩,⟨Z1919,(R Z5299 u84 84),Z1919,Z1919⟩,⟨(R Z2724 u54 54),Z6132,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R (R Z6971 u28 28) u70 70),(R u1 Z414 1)⟩,⟨Z1268,(R Z4870 u38 38),(R Z7674 u28 28),Z1268⟩,⟨(R u106 Z2180 106),(R Z5476 u38 38),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2965,Z6306,Z2965,Z2965⟩⟩,⟨⟨Z593,(R Z4084 u36 36),(R Z7114 u28 28),Z593⟩,⟨Z1423,(R (R Z5062 u84 84) u96 96),Z1423,Z1423⟩,⟨Z2352,(R Z5748 u96 96),Z2352,Z2352⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6535,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,Z6749,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R Z4384 u36 36),(R Z7277 u104 104),(R u15 Z765 15)⟩,⟨Z1765,(R (R Z5211 u84 84) u96 96),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6030 u70 70),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,Z6882,(R u1 Z200 1)⟩,⟨Z1037,Z4634,Z7476,Z1037⟩,⟨Z1996,(R (R Z5330 u36 36) u86 86),Z1996,Z1996⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6175,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨Z460,Z3847,(R Z6997 u70 70),Z460⟩,⟨Z1305,(R (R Z4926 u84 84) u96 96),Z7720,Z1305⟩,⟨Z2230,(R Z5553 u38 38),Z2230,Z2230⟩,⟨(R u106 Z3007 106),Z6408,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4136,Z7149,(R u79 Z645 79)⟩,⟨Z1478,(R Z5082 u86 86),Z1478,Z1478⟩,⟨(R u126 Z2388 126),(R Z5777 u36 36),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 (R u118 Z3223 118) 126),Z6567,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z6773,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4452,Z7331,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1812,(R (R Z5248 u36 36) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2633 113),(R Z6062 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3688,(R Z6906 u70 70),(R Z271 u38 38)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4740 u96 96),Z7594,(R (R Z1100 u24 24) u54 54)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5355 u86 86),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),Z6212,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z500 106),Z3883,Z7043,(R u106 Z500 106)⟩,⟨Z1327,Z4967,Z7841,Z1327⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5619 u38 38),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6454 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z684,Z4180,Z7182,Z684⟩,⟨Z1502,(R Z5127 u96 96),Z1502,Z1502⟩,⟨Z2454,(R Z5809 u38 38),Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z6619,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,Z6814,(R u1 Z104 1)⟩,⟨(R Z914 u84 84),(R Z4522 u96 96),Z7358,(R Z914 u84 84)⟩,⟨Z1871,(R (R Z5272 u36 36) u84 84),Z1871,Z1871⟩,⟨(R Z2673 u36 36),(R Z6092 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3724,(R (R Z6934 u28 28) u70 70),(R u79 Z343 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4790 u38 38) u86 86),(R Z7643 u28 28),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5380 u36 36) u86 86),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2912,Z6254,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z544 79),(R Z4009 u36 36),Z7071,(R u79 Z544 79)⟩,⟨(R Z1366 u28 28),(R Z5017 u36 36),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2319,(R Z5678 u38 38),Z2319,Z2319⟩,⟨(R u108 Z3109 108),Z6494,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4238 u84 84),Z7221,(R Z723 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5152 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2517 49),Z5930,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3274 63),Z6671,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z6732,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z4302 u86 86),Z7247,(R u79 Z751 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5196 u84 84) u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2541,Z6000,Z2541,Z2541⟩⟩,⟨⟨Z174,Z3613,Z6847,Z174⟩,⟨Z969,(R Z4584 u36 36),(R Z7428 u28 28),Z969⟩,⟨(R u118 Z1956 118),(R Z5307 u84 84),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6143 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3799,(R (R (R Z6975 u28 28) u70 70) u104 104),(R u1 Z426 1)⟩,⟨Z1282,(R Z4874 u38 38),(R Z7686 u28 28),Z1282⟩,⟨Z2203,(R Z5523 u38 38),Z2203,Z2203⟩,⟨(R Z2989 u42 42),Z6311,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z602,Z4098,Z7119,Z602⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5067 u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R (R (R Z2374 u38 38) u42 42) u62 62),(R (R Z5756 u36 36) u38 38),(R (R (R Z2374 u38 38) u42 42) u62 62),(R (R (R Z2374 u38 38) u42 42) u62 62)⟩,⟨(R u127 Z3165 127),Z6540,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,Z6754,(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4404,Z7287,(R u79 Z785 79)⟩,⟨(R Z1786 u36 36),(R Z5223 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,(R Z6036 u70 70),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R Z6888 u70 70),(R u65 Z232 65)⟩,⟨Z1048,Z4678,(R Z7567 u28 28),Z1048⟩,⟨Z2015,(R Z5335 u86 86),Z2015,Z2015⟩,⟨(R u63 Z2811 63),(R Z6188 u28 28),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3858,(R (R Z7018 u70 70) u104 104),(R Z481 u42 42)⟩,⟨(R Z1310 u28 28),(R Z4932 u84 84),Z7737,(R Z1310 u28 28)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5557 u38 38),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3018,Z6420,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),(R Z4146 u96 96),(R Z7157 u104 104),(R u79 Z656 79)⟩,⟨Z1482,(R Z5086 u86 86),Z1482,Z1482⟩,⟨(R u106 Z2392 106),(R Z5783 u36 36),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3234 63),Z6580,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R Z6781 u28 28),(R u65 Z65 65)⟩,⟨Z864,(R Z4470 u96 96),(R Z7335 u28 28),Z864⟩,⟨Z1817,(R Z5254 u84 84),Z1817,Z1817⟩,⟨Z2645,(R Z6068 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z308 15),Z3692,(R (R Z6910 u70 70) u104 104),(R u15 Z308 15)⟩,⟨Z1142,(R Z4752 u86 86),(R Z7617 u104 104),Z1142⟩,⟨Z2083,(R (R (R Z5363 u36 36) u86 86) u96 96),Z2083,Z2083⟩,⟨Z2865,Z6224,Z2865,Z2865⟩⟩,⟨⟨(R u106 Z504 106),Z3894,Z7049,(R u106 Z504 106)⟩,⟨Z1331,Z4974,Z1331,Z1331⟩,⟨(R u108 Z2286 108),(R (R Z5653 u36 36) u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3071,(R Z6462 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z690,(R (R Z4191 u84 84) u86 86),Z7191,Z690⟩,⟨Z1508,Z5134,Z1508,Z1508⟩,⟨(R Z2477 u44 44),Z5823,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3258 127),(R Z6631 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R Z6819 u28 28),(R u65 Z118 65)⟩,⟨Z923,(R Z4538 u96 96),Z7374,Z923⟩,⟨(R Z1892 u38 38),(R (R Z5277 u38 38) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2684,Z6104,Z2684,Z2684⟩⟩,⟨⟨Z354,Z3746,(R Z6940 u70 70),Z354⟩,⟨Z1235,(R Z4829 u38 38),(R Z7649 u28 28),Z1235⟩,⟨(R u106 Z2167 106),(R (R Z5386 u38 38) u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2929 49),(R Z6268 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4032,Z7081,(R u79 Z556 79)⟩,⟨Z1375,(R Z5023 u38 38),Z1375,Z1375⟩,⟨Z2328,(R (R Z5711 u36 36) u96 96),Z2328,Z2328⟩,⟨(R u108 Z3113 108),Z6500,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4257 u86 86),(R Z7227 u28 28),(R u15 Z729 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5157 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z5950,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z6700,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,Z6737,(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R Z4332 u36 36),Z7253,(R u79 Z757 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5200 u84 84) u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2549 49),Z6016,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3617,Z6857,(R Z188 u84 84)⟩,⟨Z986,(R Z4606 u38 38),(R Z7437 u104 104),Z986⟩,⟨Z1977,(R Z5314 u86 86),Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6156,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3826,(R (R Z6981 u28 28) u70 70),(R u65 Z441 65)⟩,⟨Z1287,Z4907,Z7693,Z1287⟩,⟨(R Z2212 u44 44),(R Z5540 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z2994 106),(R Z6324 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u108 Z609 108),Z4108,Z7124,(R u108 Z609 108)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5071 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z5762 u36 36),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨(R u126 (R u118 Z3212 118) 126),Z6547,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z6758,(R u1 Z36 1)⟩,⟨(R u79 Z791 79),Z4412,(R Z7295 u28 28),(R u79 Z791 79)⟩,⟨Z1796,(R Z5227 u84 84),Z1796,Z1796⟩,⟨(R u49 Z2606 49),(R Z6043 u70 70),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3661,(R (R Z6894 u70 70) u104 104),(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),Z4698,(R (R Z7571 u28 28) u104 104),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),(R Z5340 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),Z6196,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z485 u42 42),Z3863,(R Z7026 u70 70),(R Z485 u42 42)⟩,⟨Z1317,(R Z4940 u86 86),Z7767,Z1317⟩,⟨(R u108 Z2274 108),Z5579,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3030 63),Z6439,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4156 u38 38),Z7171,(R u79 Z660 79)⟩,⟨Z1493,(R Z5105 u36 36),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5791 u38 38),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),Z6599,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3505,Z6787,(R Z87 u70 70)⟩,⟨Z879,Z4490,(R Z7342 u28 28),Z879⟩,⟨(R u108 Z1852 108),(R (R Z5260 u84 84) u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2658,(R (R Z6076 u70 70) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u15 Z318 15),Z3699,(R Z6916 u70 70),(R u15 Z318 15)⟩,⟨(R u88 Z1158 88),(R (R Z4768 u84 84) u86 86),(R Z7633 u28 28),(R u88 Z1158 88)⟩,⟨(R Z2105 u42 42),(R (R Z5370 u86 86) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2884 u24 24),Z6236,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z518 15),Z3954,Z7055,(R u15 Z518 15)⟩,⟨Z1335,(R Z4981 u36 36),Z1335,Z1335⟩,⟨Z2300,(R Z5659 u96 96),Z2300,Z2300⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6470 u28 28),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z695,(R (R Z4212 u84 84) u96 96),Z7198,Z695⟩,⟨Z1517,(R (R Z5139 u38 38) u96 96),Z1517,Z1517⟩,⟨(R u108 Z2493 108),Z5858,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3262 127),(R Z6643 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3555,(R Z6825 u28 28),(R u65 Z129 65)⟩,⟨Z934,(R Z4546 u96 96),Z7394,Z934⟩,⟨Z1897,(R (R Z5282 u38 38) u84 84),Z1897,Z1897⟩,⟨(R Z2696 u84 84),Z6112,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z377 u24 24),Z3760,(R (R Z6959 u28 28) u70 70),(R Z377 u24 24)⟩,⟨Z1242,(R Z4855 u96 96),(R Z7657 u28 28),Z1242⟩,⟨(R u106 Z2172 106),(R Z5404 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2946 113),Z6280,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z567,(R Z4058 u86 86),(R Z7100 u104 104),Z567⟩,⟨Z1382,(R Z5027 u38 38),Z1382,Z1382⟩,⟨Z2340,(R (R Z5717 u38 38) u96 96),Z2340,Z2340⟩,⟨(R u108 Z3117 108),(R Z6508 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4263 u86 86),(R (R Z7231 u28 28) u104 104),(R u15 Z738 15)⟩,⟨(R Z1630 u24 24),(R Z5162 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),Z5960,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z6714 u70 70),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,Z6742,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z4356,Z7264,(R u15 Z761 15)⟩,⟨(R u106 Z1755 106),(R (R Z5206 u84 84) u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2569 113),Z6025,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3632,Z6871,(R Z192 u84 84)⟩,⟨Z1023,Z4626,Z7443,Z1023⟩,⟨Z1984,(R Z5323 u86 86),Z1984,Z1984⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6167,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R u65 Z450 65),Z3831,(R Z6988 u70 70),(R u65 Z450 65)⟩,⟨Z1295,Z4916,(R Z7714 u104 104),Z1295⟩,⟨(R u108 Z2219 108),(R Z5547 u36 36),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3002 126),Z6340,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z618,Z4116,Z7133,Z618⟩,⟨Z1465,(R (R Z5077 u86 86) u96 96),Z1465,Z1465⟩,⟨(R u126 Z2384 126),(R Z5766 u36 36),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 (R u118 Z3218 118) 126),Z6558,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R Z6767 u28 28),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4426 u96 96),Z7304,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1801,(R Z5233 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2622 113),(R (R Z6054 u28 28) u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z261,Z3668,(R Z6900 u70 70),Z261⟩,⟨Z1082,Z4714,(R Z7577 u28 28),Z1082⟩,⟨Z2038,(R Z5348 u86 86),Z2038,Z2038⟩,⟨(R u127 Z2841 127),Z6204,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3875,Z7037,(R u106 Z495 106)⟩,⟨Z1322,(R Z4944 u86 86),(R Z7820 u104 104),Z1322⟩,⟨(R u108 Z2278 108),(R Z5609 u36 36),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3050 127),Z6447,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z677,Z4172,Z7177,Z677⟩,⟨Z1497,Z5110,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5802 u38 38),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z6607,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R Z6806 u28 28),(R u1 Z91 1)⟩,⟨Z889,Z4502,Z7350,Z889⟩,⟨(R u108 Z1859 108),(R (R Z5265 u84 84) u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2668 u36 36),(R Z6087 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3706,(R Z6921 u70 70),(R u79 Z334 79)⟩,⟨Z1171,(R Z4776 u84 84),(R Z7637 u28 28),Z1171⟩,⟨(R u106 Z2112 106),(R (R Z5376 u36 36) u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u118 Z2896 118),(R Z6246 u28 28),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z530 15),(R Z3986 u86 86),Z7059,(R u15 Z530 15)⟩,⟨Z1339,(R Z5008 u96 96),Z1339,Z1339⟩,⟨Z2304,(R Z5669 u36 36),Z2304,Z2304⟩,⟨Z3101,(R Z6482 u28 28),Z3101,Z3101⟩⟩,⟨⟨(R Z719 u70 70),(R Z4222 u84 84),Z7216,(R Z719 u70 70)⟩,⟨(R u126 Z1536 126),(R Z5145 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2511 49),Z5914,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),Z6659,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z146,Z3572,Z6831,Z146⟩,⟨Z943,(R Z4560 u36 36),Z7419,Z943⟩,⟨Z1906,(R Z5288 u84 84),Z1906,Z1906⟩,⟨Z2700,(R Z6124 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3764,(R Z6965 u70 70),(R (R Z401 u70 70) u104 104)⟩,⟨Z1261,(R Z4863 u36 36),(R (R Z7667 u28 28) u104 104),Z1261⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5421 u36 36),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u113 Z2955 113),Z6292,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4072,(R Z7108 u28 28),(R (R Z588 u28 28) u44 44)⟩,⟨Z1389,Z5052,Z1389,Z1389⟩,⟨Z2344,(R (R Z5723 u38 38) u96 96),Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z6523,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4276 u36 36) u86 86),(R Z7237 u28 28),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5168,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z5980,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R (R Z6719 u28 28) u70 70),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z6728 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4294 u86 86),Z7242,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5193 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z5991,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3591,Z6838,(R Z165 u36 36)⟩,⟨(R Z965 u84 84),(R Z4576 u36 36),(R Z7425 u28 28),(R Z965 u84 84)⟩,⟨Z1920,(R Z5300 u84 84),Z1920,Z1920⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6136,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3793,(R (R Z6972 u28 28) u70 70),(R u1 Z415 1)⟩,⟨Z1273,(R Z4871 u38 38),(R Z7675 u28 28),Z1273⟩,⟨(R u106 Z2182 106),(R Z5477 u38 38),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2986 u42 42) u62 62),Z6307,(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4086 u38 38),(R Z7115 u28 28),(R u108 Z595 108)⟩,⟨Z1424,(R (R Z5063 u36 36) u84 84),Z1424,Z1424⟩,⟨(R (R (R Z2369 u38 38) u42 42) u62 62),(R Z5750 u96 96),(R (R (R Z2369 u38 38) u42 42) u62 62),(R (R (R Z2369 u38 38) u42 42) u62 62)⟩,⟨(R u127 Z3162 127),Z6536,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3432,Z6751,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R Z4388 u38 38),Z7279,(R u15 Z766 15)⟩,⟨Z1782,(R (R Z5212 u36 36) u84 84),Z1782,Z1782⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6032 u70 70),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3641,(R Z6884 u70 70),(R u1 Z201 1)⟩,⟨Z1038,Z4636,Z7483,Z1038⟩,⟨Z2001,(R (R Z5331 u38 38) u86 86),Z2001,Z2001⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6176,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z465,Z3848,(R Z6998 u70 70),Z465⟩,⟨Z1306,(R (R Z4928 u38 38) u84 84),Z7727,Z1306⟩,⟨Z2235,(R Z5554 u38 38),Z2235,Z2235⟩,⟨(R u126 (R u106 Z3008 106) 126),Z6410,(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4140,Z7151,(R u79 Z646 79)⟩,⟨Z1479,(R Z5083 u86 86),Z1479,Z1479⟩,⟨Z2389,(R Z5779 u36 36),Z2389,Z2389⟩,⟨(R u126 Z3226 126),Z6568,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z6775,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4456,(R Z7332 u28 28),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,(R (R Z5249 u38 38) u84 84),Z1813,Z1813⟩,⟨(R u113 Z2634 113),(R Z6063 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3689,(R Z6907 u70 70),(R Z272 u38 38)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4742 u38 38),Z7596,(R (R Z1102 u24 24) u54 54)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5359 u86 86),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),Z6220,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z501 106),Z3884,Z7044,(R u106 Z501 106)⟩,⟨Z1328,(R Z4968 u96 96),Z7850,Z1328⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5621 u38 38),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6456 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z686,Z4182,Z7184,Z686⟩,⟨Z1503,(R Z5128 u36 36),Z1503,Z1503⟩,⟨Z2468,(R Z5811 u38 38),Z2468,Z2468⟩,⟨(R u127 Z3255 127),Z6620,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,Z6815,(R u65 Z115 65)⟩,⟨(R Z915 u86 86),(R Z4524 u96 96),Z7359,(R Z915 u86 86)⟩,⟨Z1885,(R (R Z5273 u36 36) u84 84),Z1885,Z1885⟩,⟨Z2678,(R Z6098 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z344 79),Z3739,(R Z6935 u70 70),(R u79 Z344 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4816 u36 36),(R Z7644 u28 28),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5382 u38 38) u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u49 Z2920 49),Z6256,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4012 u36 36),Z7072,(R u79 Z545 79)⟩,⟨Z1369,(R Z5018 u36 36),Z1369,Z1369⟩,⟨Z2321,Z5702,Z2321,Z2321⟩,⟨Z3110,Z6495,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z726 15),(R Z4242 u84 84),Z7223,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5153 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z5938,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6672,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,Z6733,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R Z4306 u86 86),Z7248,(R u79 Z753 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2543 49),(R Z6003 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z178,Z3614,Z6848,Z178⟩,⟨Z973,(R Z4592 u38 38),(R Z7431 u28 28),Z973⟩,⟨(R u118 Z1958 118),(R Z5308 u84 84),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2738 113),(R Z6144 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R (R Z6976 u28 28) u70 70),(R u65 Z434 65)⟩,⟨Z1283,Z4878,Z7688,Z1283⟩,⟨Z2204,Z5530,Z2204,Z2204⟩,⟨(R (R Z2990 u42 42) u62 62),Z6312,(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨Z605,Z4100,Z7120,Z605⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5068 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u106 Z2375 106),(R (R Z5757 u36 36) u38 38),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3166 127),(R Z6543 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,Z6755,(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4406,Z7289,(R u79 Z786 79)⟩,⟨(R Z1787 u36 36),(R (R Z5224 u84 84) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2596 49),(R Z6038 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R (R Z6889 u28 28) u70 70),(R u65 Z233 65)⟩,⟨Z1063,Z4680,(R Z7568 u28 28),Z1063⟩,⟨Z2016,(R Z5336 u86 86),Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z6192,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3860,(R (R Z7019 u70 70) u104 104),(R Z482 u42 42)⟩,⟨(R Z1314 u28 28),(R Z4933 u84 84),Z7738,(R Z1314 u28 28)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5562,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3023 63),(R Z6424 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4148 u96 96),Z7159,(R u79 Z657 79)⟩,⟨Z1490,(R Z5093 u38 38),Z1490,Z1490⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z5784 u36 36),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨(R u63 Z3235 63),Z6587,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,Z6782,(R u65 Z69 65)⟩,⟨Z875,(R Z4476 u36 36),(R (R Z7336 u28 28) u104 104),Z875⟩,⟨(R u108 Z1846 108),(R Z5256 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2647,(R Z6071 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z309 15),Z3694,(R Z6911 u70 70),(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),(R Z4758 u36 36),Z7619,(R Z1153 u24 24)⟩,⟨Z2095,(R (R (R Z5364 u38 38) u86 86) u96 96),Z2095,Z2095⟩,⟨Z2876,Z6231,Z2876,Z2876⟩⟩,⟨⟨(R u106 Z505 106),(R Z3911 u86 86),Z7050,(R u106 Z505 106)⟩,⟨Z1332,Z4975,Z1332,Z1332⟩,⟨(R u108 Z2288 108),(R (R Z5654 u38 38) u96 96),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3073,(R Z6464 u28 28),Z3073,Z3073⟩⟩,⟨⟨Z691,(R Z4202 u84 84),Z7192,Z691⟩,⟨Z1511,Z5135,Z1511,Z1511⟩,⟨Z2478,Z5824,Z2478,Z2478⟩,⟨(R u127 Z3259 127),(R Z6632 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R Z6820 u28 28),(R u65 Z126 65)⟩,⟨Z924,(R Z4540 u96 96),(R Z7380 u104 104),Z924⟩,⟨(R Z1893 u38 38),(R (R Z5279 u38 38) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2690,Z6106,Z2690,Z2690⟩⟩,⟨⟨Z364,Z3749,(R Z6942 u70 70),Z364⟩,⟨Z1236,(R Z4839 u36 36),(R Z7651 u28 28),Z1236⟩,⟨(R u106 Z2169 106),(R (R Z5387 u38 38) u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2932 49),Z6270,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4044,(R Z7095 u28 28),(R u79 Z557 79)⟩,⟨Z1376,(R Z5024 u38 38),Z1376,Z1376⟩,⟨Z2330,(R (R Z5713 u36 36) u96 96),Z2330,Z2330⟩,⟨(R u108 Z3114 108),Z6503,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4258 u86 86),(R Z7228 u28 28),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5159 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),Z5951,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),Z6707,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z6738,(R u65 Z20 65)⟩,⟨Z758,(R Z4334 u38 38),Z7254,Z758⟩,⟨(R u106 Z1749 106),(R (R Z5202 u84 84) u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2550 49),Z6018,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z189,Z3618,Z6862,Z189⟩,⟨(R (R Z991 u24 24) u28 28),(R Z4608 u38 38),Z7438,(R (R Z991 u24 24) u28 28)⟩,⟨Z1978,(R Z5315 u86 86),Z1978,Z1978⟩,⟨(R u113 Z2745 113),Z6159,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3828,(R Z6982 u70 70),(R u65 Z446 65)⟩,⟨Z1288,(R Z4910 u96 96),Z7694,Z1288⟩,⟨(R Z2214 u44 44),(R (R Z5542 u36 36) u38 38),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 (R u106 Z2997 106) 126),Z6328,(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u108 Z610 108),Z4110,Z7125,(R u108 Z610 108)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5073 u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u106 Z2381 106),(R Z5763 u36 36),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u126 Z3213 126),Z6548,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z6760,(R u1 Z37 1)⟩,⟨(R u79 Z793 79),Z4414,Z7296,(R u79 Z793 79)⟩,⟨Z1797,(R Z5229 u84 84),Z1797,Z1797⟩,⟨(R u49 Z2608 49),(R Z6044 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3663,(R Z6895 u70 70),(R Z244 u70 70)⟩,⟨(R Z1074 u86 86),Z4700,(R Z7572 u28 28),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R (R Z5342 u36 36) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2834 127),Z6199,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z488,Z3864,(R Z7031 u70 70),Z488⟩,⟨Z1318,(R (R Z4941 u86 86) u96 96),(R Z7800 u104 104),Z1318⟩,⟨(R u108 Z2275 108),Z5582,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3037 63),Z6440,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z669,Z4158,Z7173,Z669⟩,⟨Z1494,(R Z5106 u38 38),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5792 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z6600,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z6789,Z88⟩,⟨Z885,Z4494,Z7343,Z885⟩,⟨(R u108 Z1853 108),(R (R Z5262 u84 84) u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2660,(R Z6079 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u15 Z320 15),Z3701,(R Z6917 u70 70),(R u15 Z320 15)⟩,⟨(R u88 Z1159 88),(R Z4770 u84 84),(R Z7634 u28 28),(R u88 Z1159 88)⟩,⟨(R Z2107 u42 42),(R (R Z5371 u86 86) u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u118 Z2886 118),Z6242,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z519 15),Z3976,(R Z7056 u28 28),(R u15 Z519 15)⟩,⟨Z1336,(R Z4992 u36 36),Z1336,Z1336⟩,⟨Z2301,(R Z5660 u96 96),Z2301,Z2301⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6472 u28 28),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z703,(R (R Z4214 u36 36) u84 84),Z7199,Z703⟩,⟨(R Z1523 u62 62),(R Z5140 u96 96),(R Z1523 u62 62),(R Z1523 u62 62)⟩,⟨(R Z2504 u104 104),Z5882,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3263 127),(R Z6644 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3557,(R Z6826 u28 28),(R u65 Z130 65)⟩,⟨Z939,(R (R Z4554 u36 36) u38 38),Z7396,Z939⟩,⟨Z1899,(R (R Z5283 u38 38) u84 84),Z1899,Z1899⟩,⟨(R Z2697 u84 84),Z6118,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z378 u24 24),Z3761,(R Z6960 u70 70),(R Z378 u24 24)⟩,⟨Z1247,(R (R Z4859 u36 36) u38 38),(R Z7659 u28 28),Z1247⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5409 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u113 Z2947 113),Z6282,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z576,(R Z4060 u86 86),Z7104,Z576⟩,⟨Z1383,Z5030,Z1383,Z1383⟩,⟨Z2341,(R (R Z5720 u38 38) u96 96),Z2341,Z2341⟩,⟨Z3119,Z6511,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z739 15),(R Z4266 u86 86),(R Z7232 u28 28),(R u15 Z739 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5163 u38 38),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2530 113),Z5964,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z6715 u70 70),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z6744,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z4360,Z7268,(R u15 Z762 15)⟩,⟨(R u106 Z1756 106),(R Z5208 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2570 113),Z6026,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3633,Z6873,(R Z193 u84 84)⟩,⟨Z1025,Z4628,Z7450,Z1025⟩,⟨Z1989,(R Z5327 u86 86),Z1989,Z1989⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6168,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R u65 Z452 65),Z3832,(R Z6989 u70 70),(R u65 Z452 65)⟩,⟨Z1296,Z4917,(R Z7715 u104 104),Z1296⟩,⟨(R u108 Z2223 108),(R Z5548 u36 36),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 (R u106 Z3003 106) 126),Z6348,(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4122 u84 84),Z7134,(R u15 Z621 15)⟩,⟨Z1468,(R (R Z5078 u36 36) u86 86),Z1468,Z1468⟩,⟨(R u106 Z2385 106),(R Z5774 u36 36),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u126 Z3219 126),Z6559,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z6768,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4432 u36 36),Z7306,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R (R Z5237 u36 36) u84 84),Z1808,Z1808⟩,⟨(R u113 Z2623 113),(R (R Z6056 u28 28) u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z268,Z3670,(R Z6901 u70 70),Z268⟩,⟨Z1084,Z4716,Z7578,Z1084⟩,⟨Z2039,(R (R Z5352 u86 86) u96 96),Z2039,Z2039⟩,⟨(R u127 Z2846 127),(R Z6207 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z497,Z3880,Z7038,Z497⟩,⟨Z1323,(R Z4947 u86 86),(R Z7827 u104 104),Z1323⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5611 u36 36),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3051 127),Z6448,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z678,Z4174,Z7178,Z678⟩,⟨Z1499,Z5111,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5803 u38 38),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z6608,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,Z6807,(R u1 Z92 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4516 u36 36) u96 96),Z7352,(R (R Z911 u84 84) u86 86)⟩,⟨Z1860,(R (R Z5266 u84 84) u96 96),Z1860,Z1860⟩,⟨(R Z2670 u36 36),(R Z6088 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3716,(R Z6922 u70 70),(R u79 Z335 79)⟩,⟨Z1181,(R Z4778 u84 84),(R Z7639 u28 28),Z1181⟩,⟨(R u106 Z2115 106),(R (R Z5377 u36 36) u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6248 u28 28),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u15 Z531 15),Z3996,Z7064,(R u15 Z531 15)⟩,⟨Z1340,(R (R Z5012 u36 36) u38 38),Z1340,Z1340⟩,⟨Z2313,(R Z5670 u36 36),Z2313,Z2313⟩,⟨(R u108 Z3105 108),(R Z6484 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z720,(R Z4230 u84 84),Z7217,Z720⟩,⟨(R u126 Z1545 126),(R Z5146 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u49 Z2514 49),Z5915,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z6660,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z149,Z3575,(R Z6832 u104 104),Z149⟩,⟨Z960,(R Z4568 u36 36),Z7420,Z960⟩,⟨Z1911,(R Z5289 u84 84),Z1911,Z1911⟩,⟨(R u49 Z2712 49),Z6128,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z406,Z3765,(R Z6967 u70 70),Z406⟩,⟨Z1262,(R Z4864 u36 36),(R (R Z7669 u28 28) u104 104),Z1262⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5422 u38 38),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u113 Z2956 113),Z6300,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4074,(R Z7109 u28 28),(R (R Z589 u28 28) u44 44)⟩,⟨Z1390,(R (R Z5057 u84 84) u86 86),Z1390,Z1390⟩,⟨Z2345,(R Z5730 u96 96),Z2345,Z2345⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6524,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4278 u38 38) u86 86),Z7238,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5170,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R Z5982 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z6720 u70 70),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R Z6730 u70 70),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R Z4298 u86 86),Z7244,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5194 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2539 113),Z5992,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3595,Z6840,(R Z167 u36 36)⟩,⟨(R Z966 u84 84),(R Z4578 u36 36),(R Z7426 u28 28),(R Z966 u84 84)⟩,⟨Z1922,(R Z5304 u84 84),Z1922,Z1922⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6139,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z421 1),Z3794,(R (R Z6973 u28 28) u70 70),(R u1 Z421 1)⟩,⟨Z1274,(R Z4872 u38 38),(R Z7682 u28 28),Z1274⟩,⟨(R u106 Z2187 106),(R Z5521 u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2987 u62 62),Z6308,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4088 u38 38),(R Z7117 u28 28),(R u108 Z600 108)⟩,⟨Z1430,(R (R Z5064 u38 38) u84 84),Z1430,Z1430⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5753 u36 36) u38 38),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),Z6538,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,(R Z6752 u28 28),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4390,Z7280,(R u15 Z767 15)⟩,⟨Z1783,(R (R Z5213 u38 38) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2576 113),(R Z6034 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3642,(R Z6885 u70 70),(R u1 Z206 1)⟩,⟨Z1039,Z4642,Z7485,Z1039⟩,⟨Z2002,(R Z5332 u86 86),Z2002,Z2002⟩,⟨Z2806,Z6184,Z2806,Z2806⟩⟩,⟨⟨Z470,Z3849,(R Z7000 u70 70),Z470⟩,⟨Z1307,(R Z4929 u84 84),Z7729,Z1307⟩,⟨Z2241,(R Z5555 u38 38),Z2241,Z2241⟩,⟨(R u126 Z3009 126),Z6412,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4142,(R Z7154 u104 104),(R u79 Z647 79)⟩,⟨Z1480,(R Z5084 u86 86),Z1480,Z1480⟩,⟨(R u126 Z2390 126),(R Z5780 u36 36),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u63 Z3232 63),Z6572,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,Z6778,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4460,(R Z7333 u28 28),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,(R Z5252 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2635 113),(R Z6064 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3690,(R Z6908 u70 70),(R Z273 u38 38)⟩,⟨Z1129,Z4747,Z7604,Z1129⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5360 u86 86),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2855,Z6222,Z2855,Z2855⟩⟩,⟨⟨Z502,Z3885,(R Z7046 u104 104),Z502⟩,⟨Z1329,(R Z4970 u38 38),Z1329,Z1329⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5622 u38 38),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6458 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,Z4184,Z7187,Z688⟩,⟨Z1505,(R Z5129 u38 38),Z1505,Z1505⟩,⟨Z2469,(R Z5812 u38 38),Z2469,Z2469⟩,⟨(R u127 Z3256 127),Z6627,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,Z6817,(R u65 Z116 65)⟩,⟨Z917,(R Z4534 u96 96),Z7361,Z917⟩,⟨Z1886,(R (R Z5274 u36 36) u84 84),Z1886,Z1886⟩,⟨Z2679,(R Z6099 u70 70),Z2679,Z2679⟩⟩,⟨⟨(R u79 Z346 79),Z3742,(R Z6936 u70 70),(R u79 Z346 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4817 u38 38),(R (R Z7645 u28 28) u104 104),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5384 u38 38) u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u49 Z2921 49),Z6260,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4014 u38 38),(R Z7075 u104 104),(R u79 Z550 79)⟩,⟨Z1370,(R Z5019 u36 36),Z1370,Z1370⟩,⟨Z2326,(R (R (R Z5708 u36 36) u38 38) u96 96),Z2326,Z2326⟩,⟨(R u108 Z3111 108),Z6496,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4246 u84 84),Z7224,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5154 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2520 49),Z5939,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6692,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,Z6735,(R u1 Z15 1)⟩,⟨(R u79 Z754 79),(R Z4308 u86 86),(R Z7250 u104 104),(R u79 Z754 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2544 49),Z6008,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z180,Z3615,Z6852,Z180⟩,⟨Z974,(R Z4600 u38 38),(R Z7433 u28 28),Z974⟩,⟨(R u118 Z1967 118),(R Z5310 u84 84),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2739 113),Z6147,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3803,(R (R Z6978 u28 28) u70 70),(R u65 Z437 65)⟩,⟨Z1285,(R Z4904 u84 84),Z7689,Z1285⟩,⟨(R Z2210 u44 44),(R (R Z5532 u36 36) u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z2991 u42 42) u62 62),Z6316,(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u108 Z606 108),Z4104,(R Z7121 u104 104),(R u108 Z606 108)⟩,⟨(R Z1443 u96 96),(R Z5069 u84 84),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u126 Z2377 126),(R (R Z5758 u36 36) u38 38),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z6544 u104 104),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,Z6756,(R u65 Z34 65)⟩,⟨(R u79 Z788 79),Z4408,Z7291,(R u79 Z788 79)⟩,⟨(R Z1788 u36 36),(R (R Z5225 u36 36) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6040 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3649,(R Z6890 u70 70),(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),Z4684,(R Z7569 u28 28),(R Z1070 u86 86)⟩,⟨Z2019,(R Z5337 u86 86),Z2019,Z2019⟩,⟨(R u63 Z2815 63),Z6194,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3861,(R Z7023 u70 70),(R Z483 u42 42)⟩,⟨Z1315,(R Z4934 u84 84),(R Z7751 u104 104),Z1315⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5564,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3024 63),Z6428,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4150 u36 36),Z7160,(R u79 Z658 79)⟩,⟨Z1491,Z5103,Z1491,Z1491⟩,⟨(R u126 Z2394 126),(R Z5786 u36 36),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u63 Z3241 63),Z6588,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z6783,(R u65 Z70 65)⟩,⟨Z877,(R Z4478 u38 38),(R Z7339 u28 28),Z877⟩,⟨Z1847,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1847,Z1847⟩,⟨Z2654,(R Z6072 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R u15 Z315 15),Z3696,(R Z6913 u70 70),(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),(R Z4759 u38 38),Z7629,(R Z1154 u24 24)⟩,⟨Z2096,(R (R Z5365 u86 86) u96 96),Z2096,Z2096⟩,⟨(R (R Z2881 u24 24) u54 54),Z6232,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z506,Z3918,Z7052,Z506⟩,⟨Z1333,Z4976,Z1333,Z1333⟩,⟨(R u108 Z2293 108),(R Z5655 u96 96),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3082,(R (R Z6466 u28 28) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z692,(R Z4206 u84 84),(R Z7195 u104 104),Z692⟩,⟨Z1512,Z5136,Z1512,Z1512⟩,⟨(R Z2479 u44 44),Z5828,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3260 127),(R Z6639 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R Z6821 u28 28),(R u65 Z127 65)⟩,⟨Z925,(R Z4542 u96 96),Z7384,Z925⟩,⟨(R Z1894 u38 38),(R (R Z5280 u38 38) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2694,Z6108,Z2694,Z2694⟩⟩,⟨⟨Z366,Z3756,(R Z6943 u70 70),Z366⟩,⟨Z1238,(R (R Z4849 u36 36) u96 96),(R (R Z7653 u28 28) u104 104),Z1238⟩,⟨(R u106 Z2170 106),(R (R Z5388 u38 38) u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2940 113),Z6272,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z562,Z4052,Z7096,Z562⟩,⟨Z1377,(R Z5025 u38 38),Z1377,Z1377⟩,⟨Z2338,(R (R Z5714 u36 36) u96 96),Z2338,Z2338⟩,⟨Z3115,Z6504,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z732 15),(R Z4259 u86 86),(R Z7229 u28 28),(R u15 Z732 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5160 u38 38),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2527 113),(R Z5956 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z6708,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z6739,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4348,Z7256,(R u15 Z759 15)⟩,⟨(R u106 Z1752 106),(R (R Z5204 u84 84) u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2551 49),Z6019,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3619,(R Z6866 u104 104),(R Z190 u84 84)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4610 u38 38),Z7440,(R (R Z995 u24 24) u28 28)⟩,⟨Z1980,(R (R Z5317 u36 36) u86 86),Z1980,Z1980⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6160,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R (R Z6985 u70 70) u104 104),(R u65 Z447 65)⟩,⟨Z1293,(R Z4911 u36 36),(R Z7705 u104 104),Z1293⟩,⟨(R u108 Z2217 108),(R Z5543 u36 36),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z2998 126),Z6336,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u108 Z611 108),Z4112,Z7127,(R u108 Z611 108)⟩,⟨Z1447,(R Z5074 u86 86),Z1447,Z1447⟩,⟨(R u126 Z2382 126),(R Z5764 u36 36),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6555,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z6763,(R u1 Z38 1)⟩,⟨(R Z810 u96 96),Z4416,Z7297,(R Z810 u96 96)⟩,⟨Z1798,(R Z5231 u84 84),Z1798,Z1798⟩,⟨(R u49 Z2610 49),(R Z6050 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z250,Z3665,(R Z6897 u70 70),Z250⟩,⟨Z1075,Z4710,(R Z7574 u28 28),Z1075⟩,⟨(R Z2028 u104 104),(R (R Z5343 u38 38) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2837 127),Z6200,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3866,(R Z7033 u70 70),(R u106 Z489 106)⟩,⟨Z1319,(R (R Z4942 u36 36) u86 86),Z7816,Z1319⟩,⟨(R u108 Z2276 108),Z5584,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3045 127),Z6445,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z671,Z4160,Z7175,Z671⟩,⟨Z1495,Z5107,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5793 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6603 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3510,Z6790,(R u1 Z89 1)⟩,⟨Z887,Z4496,(R Z7346 u104 104),Z887⟩,⟨Z1854,(R (R Z5263 u84 84) u96 96),Z1854,Z1854⟩,⟨Z2662,(R Z6080 u70 70),Z2662,Z2662⟩⟩,⟨⟨(R u79 Z328 79),Z3703,(R Z6919 u70 70),(R u79 Z328 79)⟩,⟨(R u88 Z1161 88),(R (R Z4774 u36 36) u84 84),(R Z7635 u28 28),(R u88 Z1161 88)⟩,⟨(R Z2108 u42 42),(R (R (R Z5373 u36 36) u38 38) u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6244,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u15 Z524 15),Z3980,Z7057,(R u15 Z524 15)⟩,⟨Z1337,(R (R Z5002 u36 36) u96 96),Z1337,Z1337⟩,⟨Z2302,(R Z5661 u96 96),Z2302,Z2302⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6478 u28 28),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z709,(R (R Z4216 u36 36) u84 84),Z7201,Z709⟩,⟨Z1532,(R Z5142 u96 96),Z1532,Z1532⟩,⟨(R u49 Z2509 49),Z5886,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R Z6651 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3560,(R Z6828 u28 28),Z139⟩,⟨Z940,(R (R Z4556 u36 36) u38 38),(R Z7411 u28 28),Z940⟩,⟨Z1900,(R Z5286 u84 84),Z1900,Z1900⟩,⟨(R Z2698 u84 84),Z6120,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u88 Z385 88),Z3762,(R Z6961 u70 70),(R u88 Z385 88)⟩,⟨Z1259,(R Z4860 u36 36),(R (R Z7660 u28 28) u104 104),Z1259⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5412 u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2952 113),Z6284,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z586 u28 28),Z4064,Z7106,(R Z586 u28 28)⟩,⟨Z1387,Z5043,Z1387,Z1387⟩,⟨Z2342,(R (R Z5721 u38 38) u96 96),Z2342,Z2342⟩,⟨Z3124,Z6512,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4270 u86 86) u96 96),(R Z7234 u28 28),(R u15 Z741 15)⟩,⟨Z1659,Z5166,Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z5968,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z6716 u70 70),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z6745,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z4378 u96 96),Z7269,(R u15 Z763 15)⟩,⟨(R u106 Z1758 106),(R Z5209 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2571 113),Z6027,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z194,Z3635,Z6878,Z194⟩,⟨Z1026,Z4630,Z7452,Z1026⟩,⟨Z1990,(R Z5328 u86 86),Z1990,Z1990⟩,⟨(R u118 Z2791 118),Z6170,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z455,Z3842,(R Z6991 u70 70),Z455⟩,⟨Z1297,(R (R Z4921 u84 84) u86 86),(R Z7717 u104 104),Z1297⟩,⟨(R u108 Z2224 108),(R Z5549 u36 36),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3004 126),(R Z6402 u28 28),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4126 u86 86),Z7136,(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5079 u38 38) u86 86),Z1470,Z1470⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z5775 u36 36),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨(R u126 (R u118 Z3220 118) 126),Z6560,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z6769,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4438,(R Z7320 u28 28),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5243 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2624 113),(R Z6058 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3680,(R Z6902 u70 70),(R Z269 u38 38)⟩,⟨Z1093,Z4722,Z7585,Z1093⟩,⟨Z2040,(R (R Z5353 u36 36) u86 86),Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R Z6208 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3881,(R Z7041 u28 28),(R u106 Z498 106)⟩,⟨Z1325,(R Z4948 u86 86),Z7837,Z1325⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5613 u36 36),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3056 127),(R Z6450 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z680,Z4176,Z7179,Z680⟩,⟨Z1500,Z5113,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5807 u38 38),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z6615,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,Z6808,(R u1 Z101 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4518 u38 38) u96 96),Z7354,(R (R Z912 u84 84) u86 86)⟩,⟨(R u108 Z1864 108),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2671 u36 36),(R Z6090 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3719,(R Z6929 u70 70),(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),(R Z4785 u86 86),(R Z7640 u28 28),(R u88 Z1218 88)⟩,⟨(R u106 Z2116 106),(R (R Z5378 u36 36) u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6250,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z539 79),Z4002,Z7067,(R u79 Z539 79)⟩,⟨Z1341,(R Z5013 u36 36),Z1341,Z1341⟩,⟨Z2314,(R Z5676 u38 38),Z2314,Z2314⟩,⟨Z3106,(R Z6490 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R Z721 u70 70),(R Z4231 u84 84),Z7218,(R Z721 u70 70)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5148 u36 36) u38 38),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),Z5918,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),Z6663,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z158,Z3578,Z6833,Z158⟩,⟨Z961,(R Z4570 u36 36),Z7422,Z961⟩,⟨Z1912,(R Z5290 u84 84),Z1912,Z1912⟩,⟨(R u49 Z2717 49),Z6130,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3771,(R Z6968 u70 70),(R u1 Z408 1)⟩,⟨Z1265,(R Z4865 u36 36),(R (R Z7670 u28 28) u104 104),Z1265⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5429,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u113 Z2958 113),(R Z6302 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4078 u96 96),(R Z7110 u28 28),(R (R Z590 u28 28) u44 44)⟩,⟨Z1392,(R Z5059 u84 84),Z1392,Z1392⟩,⟨Z2347,(R Z5739 u96 96),Z2347,Z2347⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6530,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4282 u86 86),Z7239,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5187,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),(R Z5984 u28 28),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z6721 u70 70),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,Z6731,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R Z4300 u86 86),Z7245,(R u79 Z750 79)⟩,⟨Z1712,(R (R Z5195 u84 84) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2540 113),Z5996,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z172,Z3604,Z6845,Z172⟩,⟨(R Z967 u84 84),(R Z4580 u36 36),(R (R Z7427 u28 28) u104 104),(R Z967 u84 84)⟩,⟨Z1923,(R Z5305 u84 84),Z1923,Z1923⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6140,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z424 1),Z3797,(R (R Z6974 u28 28) u70 70),(R u1 Z424 1)⟩,⟨Z1277,(R Z4873 u38 38),(R Z7684 u28 28),Z1277⟩,⟨Z2189,(R Z5522 u36 36),Z2189,Z2189⟩,⟨(R (R Z2988 u42 42) u62 62),Z6310,(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨(R u108 Z601 108),Z4090,Z7118,(R u108 Z601 108)⟩,⟨Z1436,(R Z5065 u84 84),Z1436,Z1436⟩,⟨(R (R (R Z2373 u38 38) u42 42) u62 62),(R (R Z5755 u36 36) u38 38),(R (R (R Z2373 u38 38) u42 42) u62 62),(R (R (R Z2373 u38 38) u42 42) u62 62)⟩,⟨(R u127 Z3164 127),Z6539,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z6753,(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4392,Z7282,(R u15 Z768 15)⟩,⟨Z1785,(R Z5216 u84 84),Z1785,Z1785⟩,⟨(R u113 Z2577 113),(R Z6035 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3644,(R Z6886 u70 70),(R u1 Z213 1)⟩,⟨Z1046,Z4644,Z7487,Z1046⟩,⟨Z2003,(R Z5334 u86 86),Z2003,Z2003⟩,⟨(R u63 Z2808 63),(R Z6186 u28 28),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z471,Z3854,(R (R Z7016 u70 70) u104 104),Z471⟩,⟨Z1308,(R Z4931 u84 84),Z7731,Z1308⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5556 u38 38),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u126 (R u106 Z3010 106) 126),Z6416,(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4144,(R Z7155 u104 104),(R u79 Z648 79)⟩,⟨Z1481,(R Z5085 u86 86),Z1481,Z1481⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z5781 u36 36),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨(R u63 Z3233 63),(R Z6575 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z6780,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4462,(R Z7334 u28 28),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,(R Z5253 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2636 113),(R Z6067 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z300,Z3691,(R Z6909 u70 70),Z300⟩,⟨Z1141,(R Z4751 u84 84),Z7611,Z1141⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5361 u86 86),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2859,Z6223,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z503 106),Z3886,Z7047,(R u106 Z503 106)⟩,⟨Z1330,Z4971,Z1330,Z1330⟩,⟨(R u108 Z2285 108),Z5640,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3068,(R Z6460 u28 28),Z3068,Z3068⟩⟩,⟨⟨Z689,(R (R Z4190 u84 84) u86 86),(R Z7190 u28 28),Z689⟩,⟨Z1506,Z5130,Z1506,Z1506⟩,⟨(R Z2475 u44 44),(R Z5814 u38 38),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3257 127),Z6628,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,(R Z6818 u28 28),(R u65 Z117 65)⟩,⟨Z922,(R Z4536 u96 96),Z7367,Z922⟩,⟨Z1887,(R (R Z5275 u36 36) u84 84),Z1887,Z1887⟩,⟨Z2681,(R Z6100 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z353,Z3745,(R (R Z6939 u70 70) u104 104),Z353⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4824,(R Z7648 u28 28),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5385 u38 38) u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u49 Z2927 49),Z6264,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4028,Z7079,(R u79 Z555 79)⟩,⟨Z1371,(R Z5021 u38 38),Z1371,Z1371⟩,⟨Z2327,(R (R Z5709 u36 36) u96 96),Z2327,Z2327⟩,⟨Z3112,Z6499,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z728 15),(R Z4255 u86 86),Z7226,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5155 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),Z5942,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6699,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z6736 u28 28),(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z4316,Z7251,(R u79 Z755 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5199 u38 38) u84 84) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2545 49),Z6015,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z185,Z3616,Z6855,Z185⟩,⟨Z980,(R Z4604 u38 38),Z7434,Z980⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5313 u86 86),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2743 113),Z6148,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R (R Z6979 u28 28) u70 70),(R u65 Z440 65)⟩,⟨Z1286,(R Z4905 u86 86),(R Z7690 u104 104),Z1286⟩,⟨(R Z2211 u44 44),(R (R Z5533 u38 38) u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u126 Z2992 126),Z6320,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u108 Z607 108),Z4106,Z7122,(R u108 Z607 108)⟩,⟨(R Z1444 u84 84),(R Z5070 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2379 106),(R (R Z5759 u36 36) u38 38),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u126 (R u118 Z3211 118) 126),Z6546,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R Z6757 u104 104),Z35⟩,⟨(R u79 Z789 79),Z4410,Z7294,(R u79 Z789 79)⟩,⟨(R Z1789 u36 36),(R (R Z5226 u38 38) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6042 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3651,(R Z6891 u70 70),(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),Z4696,(R Z7570 u28 28),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5338 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2820 63),Z6195,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3862,(R Z7024 u70 70),(R Z484 u42 42)⟩,⟨Z1316,(R Z4938 u86 86),Z7763,Z1316⟩,⟨(R u108 Z2273 108),Z5575,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3025 63),Z6436,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4154 u38 38),Z7167,(R u79 Z659 79)⟩,⟨Z1492,(R Z5104 u96 96),Z1492,Z1492⟩,⟨Z2401,(R Z5790 u38 38),Z2401,Z2401⟩,⟨(R u63 Z3242 63),Z6592,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,Z6785,(R u65 Z71 65)⟩,⟨Z878,Z4482,(R Z7340 u28 28),Z878⟩,⟨Z1848,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1848,Z1848⟩,⟨Z2656,(R (R Z6075 u70 70) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z317 15),Z3697,(R Z6914 u70 70),(R u15 Z317 15)⟩,⟨(R u88 Z1156 88),Z4760,Z7631,(R u88 Z1156 88)⟩,⟨(R Z2104 u42 42),(R (R Z5369 u86 86) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6234,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z512,Z3943,Z7053,Z512⟩,⟨Z1334,Z4977,Z1334,Z1334⟩,⟨Z2295,(R Z5657 u96 96),Z2295,Z2295⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6468 u28 28) u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z694,(R (R Z4210 u84 84) u96 96),Z7196,Z694⟩,⟨Z1514,(R (R Z5138 u36 36) u96 96),Z1514,Z1514⟩,⟨(R u108 Z2492 108),Z5853,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3261 127),(R Z6640 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R (R Z6822 u28 28) u104 104),(R u65 Z128 65)⟩,⟨Z927,(R Z4544 u96 96),Z7392,Z927⟩,⟨(R Z1896 u38 38),(R (R Z5281 u38 38) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2695 u84 84),Z6111,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z374 u24 24),Z3758,(R Z6945 u70 70),(R Z374 u24 24)⟩,⟨Z1241,(R (R Z4850 u38 38) u96 96),(R Z7656 u28 28),Z1241⟩,⟨(R u106 Z2171 106),(R Z5393 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2943 113),Z6278,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z565,(R Z4054 u84 84),Z7098,Z565⟩,⟨Z1381,(R Z5026 u38 38),Z1381,Z1381⟩,⟨Z2339,(R (R Z5715 u36 36) u96 96),Z2339,Z2339⟩,⟨(R u108 Z3116 108),(R Z6507 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4262 u86 86),(R Z7230 u28 28),(R u15 Z735 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5161 u38 38),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2528 113),Z5958,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z6713 u70 70),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,Z6740,(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4352,Z7261,(R u15 Z760 15)⟩,⟨(R u106 Z1753 106),(R (R Z5205 u84 84) u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6020,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z191 u84 84),Z3620,Z6870,(R Z191 u84 84)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4616 u38 38),Z7441,(R (R Z996 u24 24) u28 28)⟩,⟨Z1983,(R (R Z5318 u38 38) u86 86),Z1983,Z1983⟩,⟨(R u118 Z2782 118),Z6166,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R Z6986 u70 70),(R u65 Z449 65)⟩,⟨Z1294,(R Z4912 u38 38),(R Z7712 u104 104),Z1294⟩,⟨(R u108 Z2218 108),(R Z5546 u36 36),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z3001 106),Z6339,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z612,Z4114,(R Z7130 u104 104),Z612⟩,⟨Z1452,(R Z5076 u86 86),Z1452,Z1452⟩,⟨Z2383,(R Z5765 u36 36),Z2383,Z2383⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6556,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z6764,(R u1 Z39 1)⟩,⟨Z811,Z4422,Z7303,Z811⟩,⟨Z1799,(R Z5232 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2621 113),(R Z6052 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z255,Z3666,(R Z6898 u70 70),Z255⟩,⟨Z1081,Z4712,(R Z7575 u28 28),Z1081⟩,⟨Z2029,(R Z5344 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6203,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3868,(R Z7035 u70 70),(R u106 Z492 106)⟩,⟨Z1320,(R (R Z4943 u38 38) u86 86),(R Z7819 u104 104),Z1320⟩,⟨(R u108 Z2277 108),(R (R Z5608 u36 36) u38 38),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3049 127),Z6446,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z676,Z4170,(R Z7176 u28 28),Z676⟩,⟨Z1496,Z5109,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5794 u38 38),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6604 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3512,Z6792,(R u1 Z90 1)⟩,⟨Z888,Z4498,Z7347,Z888⟩,⟨(R u108 Z1858 108),(R (R Z5264 u84 84) u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2665,(R Z6086 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z331 79),Z3704,(R (R Z6920 u28 28) u70 70),(R u79 Z331 79)⟩,⟨(R u88 Z1162 88),(R (R Z4775 u38 38) u84 84),(R (R Z7636 u28 28) u104 104),(R u88 Z1162 88)⟩,⟨(R u106 Z2110 106),(R (R Z5374 u36 36) u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u88 Z2892 88),(R Z6245 u28 28),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z525 15),(R Z3982 u84 84),Z7058,(R u15 Z525 15)⟩,⟨Z1338,(R (R Z5003 u38 38) u96 96),Z1338,Z1338⟩,⟨Z2303,(R (R Z5663 u36 36) u38 38),Z2303,Z2303⟩,⟨(R u108 Z3100 108),(R Z6480 u28 28),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4218 u38 38) u84 84),(R Z7215 u28 28),(R Z718 u70 70)⟩,⟨(R u126 Z1533 126),(R Z5144 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2510 49),Z5890,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R Z6652 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z6829,Z141⟩,⟨Z941,(R Z4558 u36 36),Z7413,Z941⟩,⟨Z1901,(R Z5287 u84 84),Z1901,Z1901⟩,⟨(R Z2699 u84 84),(R Z6121 u28 28),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u88 Z396 88),Z3763,(R Z6962 u70 70),(R u88 Z396 88)⟩,⟨Z1260,(R Z4862 u36 36),(R Z7664 u28 28),Z1260⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5413 u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u113 Z2953 113),Z6290,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z587 u44 44),Z4068,(R Z7107 u28 28),(R Z587 u44 44)⟩,⟨Z1388,Z5044,Z1388,Z1388⟩,⟨Z2343,(R (R Z5722 u38 38) u96 96),Z2343,Z2343⟩,⟨(R u63 Z3138 63),Z6520,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4274 u36 36) u86 86),(R Z7235 u28 28),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5167,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z5972,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z6718 u70 70),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,Z6747,(R u65 Z26 65)⟩,⟨(R u15 Z764 15),(R Z4382 u36 36),(R Z7275 u104 104),(R u15 Z764 15)⟩,⟨Z1761,(R Z5210 u84 84),Z1761,Z1761⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6028,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3637,Z6880,(R u1 Z199 1)⟩,⟨Z1027,Z4632,(R Z7471 u104 104),Z1027⟩,⟨Z1993,(R (R Z5329 u86 86) u96 96),Z1993,Z1993⟩,⟨(R u126 (R u118 Z2793 118) 126),Z6172,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨Z459,Z3843,(R (R Z6994 u70 70) u104 104),Z459⟩,⟨Z1298,(R Z4923 u84 84),Z7719,Z1298⟩,⟨(R u108 Z2225 108),(R Z5551 u38 38),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z3005 106),(R Z6404 u28 28),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z634 15),Z4132,Z7144,(R u15 Z634 15)⟩,⟨Z1471,(R Z5080 u86 86),Z1471,Z1471⟩,⟨(R u106 Z2387 106),(R Z5776 u36 36),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u126 (R u118 Z3221 118) 126),Z6566,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R Z6772 u104 104),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4448,Z7321,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1811,(R Z5244 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2632 113),(R Z6060 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3686,(R (R Z6905 u28 28) u70 70),(R Z270 u38 38)⟩,⟨(R (R Z1098 u24 24) u54 54),Z4724,Z7587,(R (R Z1098 u24 24) u54 54)⟩,⟨Z2050,(R (R Z5354 u38 38) u86 86),Z2050,Z2050⟩,⟨(R u127 Z2849 127),Z6211,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z499,Z3882,Z7042,Z499⟩,⟨Z1326,(R Z4949 u86 86),Z7839,Z1326⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5614 u36 36),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6452 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z682,Z4178,(R Z7181 u104 104),Z682⟩,⟨Z1501,Z5115,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5808 u38 38),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z6616,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3524,Z6812,(R u1 Z103 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4520 u38 38) u96 96),(R Z7355 u104 104),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1867 u104 104),(R (R Z5269 u36 36) u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2672 u36 36),(R Z6091 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3722,(R Z6931 u70 70),(R u79 Z341 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4789 u36 36) u86 86),(R Z7642 u28 28),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,(R (R Z5379 u36 36) u86 86),Z2135,Z2135⟩,⟨(R u88 Z2903 88),Z6252,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4008 u96 96),(R Z7070 u28 28),(R u79 Z543 79)⟩,⟨(R Z1364 u28 28),(R Z5015 u36 36),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2315,(R Z5677 u38 38),Z2315,Z2315⟩,⟨(R u108 Z3107 108),(R Z6492 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4234 u84 84),(R Z7220 u104 104),(R Z722 u70 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5149 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2516 49),Z5922,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3273 63),Z6664,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3579,Z6835,(R Z163 u36 36)⟩,⟨Z962,(R Z4572 u36 36),(R Z7423 u28 28),Z962⟩,⟨Z1918,(R Z5298 u84 84),Z1918,Z1918⟩,⟨(R u49 Z2719 49),Z6131,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3773,(R Z6970 u70 70),(R u1 Z411 1)⟩,⟨Z1267,(R Z4868 u38 38),(R (R Z7672 u28 28) u104 104),Z1267⟩,⟨(R u106 Z2179 106),(R (R Z5464 u36 36) u38 38),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2961,(R Z6304 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4080 u96 96),(R (R Z7111 u28 28) u104 104),(R (R Z591 u28 28) u44 44)⟩,⟨Z1393,(R Z5061 u84 84),Z1393,Z1393⟩,⟨Z2348,(R Z5747 u96 96),Z2348,Z2348⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6532,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4284 u86 86),Z7240,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5188,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z5988,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3335,(R Z6725 u70 70),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38209 ok38209)
