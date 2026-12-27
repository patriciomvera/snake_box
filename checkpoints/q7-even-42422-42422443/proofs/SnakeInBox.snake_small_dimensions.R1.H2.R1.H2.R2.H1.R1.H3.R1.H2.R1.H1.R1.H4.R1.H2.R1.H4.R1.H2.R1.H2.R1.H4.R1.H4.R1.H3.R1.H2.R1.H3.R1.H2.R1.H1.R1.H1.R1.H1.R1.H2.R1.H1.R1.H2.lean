import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33767 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227943) (lf 747678909252026388) (lf 155653)) (node (lf 125905692565637) (lf 9150359758868735950864) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 837764095133827116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501035) (lf 1044940128319766570) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033271307) (lf 3359063) (lf 891802893421166628) (lf 5033271307)) (node (lf 16040452267) (lf 100061195714584) (lf 16040452267) (lf 16040452267)) (node (lf 63227757748243) (lf 9298239976024551850036) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528306159701) (lf 111063493083210) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161436819) (lf 878297594512916496) (lf 1098976173398786098) (lf 14161436819)) (node (lf 134702322573477) (lf 1116978477548437532) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956382669815962) (lf 1135026961187078234) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904835801273) (lf 801715507710803976) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51131384569877) (lf 927848737836482614) (lf 8560280157574954451026) (lf 51131384569877)) (node (lf 1126004372998013082) (lf 12482773050) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 860261) (lf 14496292876) (lf 860261) (lf 860261)) (node (lf 2056383) (lf 118758664650764) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3326259) (lf 1044916484390223892) (lf 1597587)) (node (lf 1035923583015338118) (lf 963849491537641488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 9150512896649229615148) (lf 6107553867) (lf 6107553867)) (node (lf 110620845065368920025317422) (lf 945860937054306354) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3020005381) (lf 3539297) (lf 118758396362790) (lf 3020005381)) (node (lf 1466419) (lf 6443139096) (lf 1466419) (lf 1466419)) (node (lf 7852433491) (lf 1135009369000771642) (lf 7852433491) (lf 7852433491)) (node (lf 136905641205941) (lf 120953527591004) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626131) (lf 878301993364799516) (lf 118759604715576) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 9298275991627431346204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 860285394489851912) (lf 6510321693) (lf 6510321693)) (node (lf 16980599003) (lf 891787500258377736) (lf 16980599003) (lf 16980599003))) (node (node (lf 270351) (lf 138549404860480) (lf 270351) (lf 270351)) (node (lf 68723839311917) (lf 16643981376) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 860280997248581652) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 945857082320945164) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3375425) (lf 8560280123490093989908) (lf 1105927)) (node (lf 129204361715851) (lf 524312) (lf 129204361715851) (lf 129204361715851)) (node (lf 614413) (lf 9150512897748741242926) (lf 614413) (lf 614413)) (node (lf 1657386792662171752) (lf 945860937456959544) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706443) (lf 3375473) (lf 93465736609834) (lf 13892706443)) (node (lf 133603213598867) (lf 138548935098396) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415255) (lf 1135020364117164096) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130803) (lf 909801896485683208) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 13423370312) (lf 120960775323708) (lf 12282159239)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 1098983321566609416) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 747678904554258444) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564823) (lf 1135026965952036954) (lf 1564823) (lf 1564823)) (node (lf 1564859) (lf 16643981396) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 1099000914557960212) (lf 66528037642343) (lf 66528037642343)) (node (lf 3383707) (lf 990900775847247884) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3293511) (lf 972875387053162532) (lf 1122313)) (node (lf 59927477723149) (lf 94564442800152) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893165199) (lf 98962489475124) (lf 13893165199) (lf 13893165199)) (node (lf 7986896947) (lf 120952655151164) (lf 7986896947) (lf 7986896947))) (node (node (lf 1319057) (lf 3539321) (lf 990889780730888242) (lf 1319057)) (node (lf 64324987412501) (lf 810733701276532764) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 1135017065582329928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259417144) (lf 6567779555349635563528) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107389979) (lf 94568939257900) (lf 1044943972449714246) (lf 6107389979)) (node (lf 16644513974) (lf 117659824472116) (lf 16644513974) (lf 16644513974)) (node (lf 1925349) (lf 122607492284428) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 891802890870751244) (lf 1056863) (lf 1056863))) (node (node (lf 303139) (lf 702640712344371216) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 6641611587432091074604) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 122606687060006) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277083) (lf 14496399372) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 801722101559345172) (lf 1106053)) (node (lf 1026919682161262724) (lf 810727103401459728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259986953) (lf 94563637657644) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 1098983323848310826) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3539287) (lf 909817291930681380) (lf 5033517067)) (node (lf 131403384971431) (lf 102258876825624) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512451469814947858) (lf 1080963973643763766) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 66528305913909) (lf 1099000918181838922) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29138736029715) (lf 981891930814890000) (lf 101162318004280) (lf 29138736029715)) (node (lf 134702591025301) (lf 927827290783072284) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057755) (lf 1135043453861691488) (lf 68725987057755) (lf 68725987057755)) (node (lf 9187586568371679461560) (lf 972878683709046792) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85837127663781805736280076) (lf 107214598307894) (lf 120960775454812) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 117660227125306) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 122610311200780) (lf 7315693605) (lf 7315693605)) (node (lf 1958111) (lf 828760191729549324) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 8117459186528457113620) (lf 2483101701)) (node (lf 32438747488267) (lf 810733698323546136) (lf 32438747488267) (lf 32438747488267)) (node (lf 12175328519692063694858) (lf 1135001672419541036) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194287) (lf 1044940128856637490) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973579) (lf 3260771) (lf 972888581327110182) (lf 1140973579)) (node (lf 92484965266054652776169490) (lf 94568469331996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241820693) (lf 1135009369000935482) (lf 6241820693) (lf 6241820693)) (node (lf 1135043461982863540) (lf 127550597431391) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 98966516703378) (lf 11544059948) (lf 1044936275868319800) (lf 98966516703378)) (node (lf 135802102669491) (lf 102266124582956) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 891817738707189768) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 9002956938666584981512) (lf 16846250203) (lf 16846250203))) (node (node (lf 188431) (lf 981897981551394894) (lf 188431) (lf 188431)) (node (lf 68723570810909) (lf 117661166649416) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 1004403881905946644) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 101162317971468) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 1098959680724369428) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 14362001432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 761869) (lf 8855256909476329340980) (lf 761869) (lf 761869)) (node (lf 16175194345) (lf 990896933730746424) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 1044953872215113770) (lf 7600842263877932630150)) (node (lf 8929061900174174208146) (lf 7379472334386467536924) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191327264458147414166) (lf 131948912214080) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1044909887320064008) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 14362894422) (lf 120953527566396) (lf 13745439023113)) (node (lf 35737953558553) (lf 113261375242286) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585337444088922204) (lf 122605478772748) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792889672658288700) (lf 81367887151116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214830105) (lf 1117024662070427760) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601592) (lf 131955757547606) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807751488355205487820872) (lf 860288694903832612) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326217) (lf 945866977925742604) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205138888510980100) (lf 3293515) (lf 7748461263454904713252) (lf 9740205138888510980100)) (node (lf 11611226276) (lf 927837185984806936) (lf 11611226276) (lf 11611226276)) (node (lf 16174932113) (lf 900818887963639860) (lf 16174932113) (lf 16174932113)) (node (lf 16577896691) (lf 134153237332028) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 3416479) (lf 972886383109128242) (lf 5570207763)) (node (lf 31339638464533) (lf 9150404801462079504412) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439131) (lf 1135017065582428232) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456473) (lf 8560027915313891016712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550643867) (lf 107213927219244) (lf 945866979670638666) (lf 12550643867)) (node (lf 33539064422427) (lf 136351522422836) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 12818284556) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 1044925280483049484) (lf 974959) (lf 974959))) (node (node (lf 1351843) (lf 100065222246416) (lf 1351843) (lf 1351843)) (node (lf 12027736550504451858438) (lf 7600869300864496861228) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925227) (lf 122610043371558) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 1098999263142838284) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 9002812830075578630164) (lf 1597573)) (node (lf 56628540203047) (lf 837748699823554576) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 1135001672419377196) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630630956) (lf 97860763222066) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3490139) (lf 118758262538276) (lf 13624369291)) (node (lf 16174669969) (lf 6442975256) (lf 16174669969) (lf 16174669969)) (node (lf 120410953375891) (lf 1116992771199860790) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 122609640243282) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 107214061027352) (lf 891813888537444408) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 85768350105628) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 105012487356424) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 891787497708158984) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 900827140340645946) (lf 134154915053676) (lf 121506840682645)) (node (lf 68723570860085) (lf 138550948364346) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 12818677772) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 118759201587212) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 106501) (lf 3440955) (lf 8117513229723985657876) (lf 106501)) (node (lf 90068884532267569981440010) (lf 85767544340504) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768011) (lf 1135001672419639340) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 122607492759602) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723147) (lf 3211625) (lf 1044926380263669798) (lf 5301723147)) (node (lf 102816619602099) (lf 102265050841116) (lf 102816619602099) (lf 102816619602099)) (node (lf 12617996332616565440534) (lf 9298276008120105762874) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 134155384815724) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 12080930868) (lf 108858899480636) (lf 1677910035)) (node (lf 100617327796375) (lf 11543412780) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832844956) (lf 945860934235734024) (lf 14832844956) (lf 14832844956)) (node (lf 2072701) (lf 1098997065461956616) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 13087014996) (lf 1319055) (lf 1319055)) (node (lf 95509714830349899919687708) (lf 138551887888456) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15638257831) (lf 909832138022010900) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 115454224334860) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 765702100633337892) (lf 11208302727)) (node (lf 24741897609229) (lf 16643981336) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339946054) (lf 7379535397975390371892) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248952553) (lf 1099000916973879352) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224988445433233416) (lf 3277173) (lf 1098971775352274986) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 9297933718055750565916) (lf 31339638579237) (lf 31339638579237)) (node (lf 136903762043081) (lf 131948912312384) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577650871) (lf 666607515668217864) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 16107462768) (lf 909835983628353606) (lf 31337759285257)) (node (lf 66524816023605) (lf 136351119769646) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585337444088922144) (lf 105014500835340) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719069) (lf 990873288056143884) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214797329) (lf 810727101253746704) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 131956025983066) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028488) (lf 1004418176631062564) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490065) (lf 111057922768908) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900799099506311300) (lf 3408207) (lf 9002839860469435924516) (lf 900799099506311300)) (node (lf 61026049777679) (lf 98961684070424) (lf 61026049777679) (lf 61026049777679)) (node (lf 16107815056) (lf 927840485727911988) (lf 16107815056) (lf 16107815056)) (node (lf 16577880275) (lf 122610043633734) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 3359103) (lf 945853785531105330) (lf 10134659219)) (node (lf 64325524299813) (lf 837755298235498524) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 1135020364117213262) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283609) (lf 747672312182259720) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627467) (lf 927848737299611694) (lf 990902975944425546) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 109963377180726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990891) (lf 108858027065356) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 891803990382395404) (lf 2105595) (lf 2105595))) (node (node (lf 1351717) (lf 117657408552976) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 8855247897879028072492) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 6567779561946705330196) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 828743702544842772) (lf 1204363)) (node (lf 127005875364007) (lf 1116971880478670864) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270217) (lf 900814489917128748) (lf 14564270217) (lf 14564270217)) (node (lf 7584211023) (lf 891817741525762098) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946263563) (lf 3440993) (lf 1098968476817391652) (lf 1946263563)) (node (lf 131953073684624) (lf 109956800512024) (lf 131953073684624) (lf 131953073684624)) (node (lf 1089990970752647314) (lf 102260219052090) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641320629) (lf 14496399455) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83418980840616371656237074) (lf 13087014936) (lf 972892980581646392) (lf 83418980840616371656237074)) (node (lf 1499191) (lf 963856088607408156) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 1004384089891045384) (lf 6510321749) (lf 6510321749)) (node (lf 8255266907) (lf 1044909887320457224) (lf 8255266907) (lf 8255266907))) (node (node (lf 120956816408724) (lf 1080971125435793466) (lf 120956816408724) (lf 120956816408724)) (node (lf 35738221977645) (lf 14362001472) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 134148203995148) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 1098976173398310924) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000343173) (lf 3277117) (lf 990910675210174484) (lf 10000343173)) (node (lf 102815948431499) (lf 11677319192) (lf 102815948431499) (lf 102815948431499)) (node (lf 1053962173196812426) (lf 927837185984954414) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 122607895019576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 3244397) (lf 828755793951522858) (lf 9731956871)) (node (lf 133603213615283) (lf 117658213859356) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415315) (lf 1117002666804314176) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896951) (lf 801715503818178568) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691175955) (lf 13087752250) (lf 990907372917112892) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 131952938975276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1044940126038065160) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 1044909887589253128) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269903) (lf 117660831187030) (lf 1269903) (lf 1269903)) (node (lf 532543) (lf 138552290541646) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 105013293449236) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 7248248844) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 765702103854563364) (lf 11208417415)) (node (lf 59926403964941) (lf 837764092583575576) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893198023) (lf 900818886352961588) (lf 13893198023) (lf 13893198023)) (node (lf 7986913395) (lf 122609103093820) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956873) (lf 3375481) (lf 828760195219259442) (lf 9731956873)) (node (lf 33538661834773) (lf 6862999529118679597084) (lf 33538661834773) (lf 33538661834773)) (node (lf 136354006221000) (lf 1135039055815114816) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528306077753) (lf 8559955857719852957704) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 16912449571) (lf 118760544239686) (lf 1269787)) (node (lf 12416630964) (lf 12080119860) (lf 12416630964) (lf 12416630964)) (node (lf 843811) (lf 93464864047116) (lf 843811) (lf 843811)) (node (lf 139105000128732) (lf 747687700647411724) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6509830161) (lf 79171279847440) (lf 6509830161) (lf 6509830161)) (node (lf 827477) (lf 16912449632) (lf 827477) (lf 827477)) (node (lf 136904835899593) (lf 122606553235492) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293461) (lf 115455969345548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 109960827576452) (lf 3195219) (lf 90167201726500) (lf 109960827576452)) (node (lf 11142328850567594819598) (lf 1080962874132037656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 1080962874132299828) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 122608834936902) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 3473791) (lf 118759202062386) (lf 12013723795)) (node (lf 101716973740197) (lf 900805692213428252) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 131948912312404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641107641) (lf 765686710691774472) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1286173) (lf 107214061436974) (lf 990910679370924114) (lf 1286173)) (node (lf 138001260044443) (lf 12214599734) (lf 138001260044443) (lf 138001260044443)) (node (lf 1597603) (lf 115461539381260) (lf 1597603) (lf 1597603)) (node (lf 2105535) (lf 828755793682972684) (lf 2105535) (lf 2105535))) (node (node (lf 10773348927598900822020) (lf 6862963493724590800912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489772093634) (lf 837764092986343468) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 93464864194602) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 972867689397911572) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 765693304540315668) (lf 155655)) (node (lf 810742502000967812) (lf 9297933711458680799248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 9297996777246626889772) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 105014769844266) (lf 7315742765) (lf 7315742765))) (node (node (lf 2885804043) (lf 3408215) (lf 9002902910864219226148) (lf 2885804043)) (node (lf 11745419407) (lf 100062001020952) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 900819985864589366) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329415253) (lf 111057922941002) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7748434236364146507923) (lf 878301992559493136) (lf 118759604322360) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 1134992876326354972) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 9298276025712291807322) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360920) (lf 9002812823478508863496) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51131384569869) (lf 107214598209590) (lf 9003002015344788996178) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 109963645616186) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 14967046156) (lf 7047258149) (lf 7047258149)) (node (lf 2023663) (lf 1044928579017981964) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 81371108704276) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 981863890047156240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181295691) (lf 9298086849239174463532) (lf 7181295691) (lf 7181295691)) (node (lf 16175194347) (lf 1004418177570586674) (lf 16175194347) (lf 16175194347))) (node (node (lf 3020136461) (lf 3162467) (lf 91266713354278) (lf 3020136461)) (node (lf 32439284424723) (lf 138546787287064) (lf 32439284424723) (lf 32439284424723)) (node (lf 5704933397) (lf 9298059835337991585850) (lf 5704933397) (lf 5704933397)) (node (lf 139104664461493) (lf 122610311331932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 89620667170844) (lf 1098997068683182136) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 95669054717996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 860288693024784392) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 9002902895471056437256) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 981894683016511560) (lf 221207) (lf 221207)) (node (lf 68723839311901) (lf 16912449600) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449927751) (lf 860285395295158292) (lf 7449927751) (lf 7449927751)) (node (lf 8657838145) (lf 118759604289548) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 990873289130475540) (lf 1006706695)) (node (lf 6862972516324592599178) (lf 13422362648) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315628107) (lf 6863008549512073887796) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200723052) (lf 1004418177973239864) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222791) (lf 3408241) (lf 8560181056392919564330) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 6641602571436743295004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 117653516222528) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 945830694041518088) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 13826023502) (lf 127557845188668) (lf 14429642887)) (node (lf 35737953558581) (lf 102266258800686) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 1099000913752653832) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 765693303332175884) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826967) (lf 131954482479200) (lf 1826967) (lf 1826967)) (node (lf 1564855) (lf 16912449620) (lf 1564855) (lf 1564855)) (node (lf 66527500755017) (lf 1004393987374891044) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178761) (lf 1044943972181000204) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 9002812838871671652388) (lf 13745036271623)) (node (lf 11068532857727317475340) (lf 1116987273641295896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8781650092016033906830) (lf 1080962874132135988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 12818677820) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 3187075) (lf 1044932977064640562) (lf 1204243)) (node (lf 33538930286629) (lf 8855247889082935050268) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357895706) (lf 963880277863219272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 6789140484234552836104) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85232590957988797898440714) (lf 927848737165393964) (lf 9003056051943247773766) (lf 85232590957988797898440714)) (node (lf 16644513972) (lf 119858847760436) (lf 16644513972) (lf 16644513972)) (node (lf 1990885) (lf 105015708942348) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 909817289648668684) (lf 1007735) (lf 1007735))) (node (node (lf 319523) (lf 702640713149677584) (lf 319523) (lf 319523)) (node (lf 12027736550504854519879) (lf 6715425585324827770924) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1117020816129425608) (lf 1004411579695415334) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391773) (lf 134154915053580) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 7748434233061047418900) (lf 1138821)) (node (lf 8412526040113556504708) (lf 9297969740255699828752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028745) (lf 94564442964012) (lf 7047028745) (lf 7047028745)) (node (lf 7584194605) (lf 1099000916034355242) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 3359067) (lf 972892979239469092) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1135009369000722456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668838203410) (lf 1116992771199598646) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727329169461) (lf 122610043732050) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46730922074131) (lf 107212048171024) (lf 1098979471933276216) (lf 46730922074131)) (node (lf 134702322458773) (lf 927827291588378652) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555816989) (lf 12818571276) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302006923448) (lf 8560117987306438590472) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663780156267462668) (lf 1080971125167358006) (lf 1098999269853921372) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 12483035194) (lf 68723839311931) (lf 68723839311931)) (node (lf 958565) (lf 127556167467020) (lf 958565) (lf 958565)) (node (lf 1958079) (lf 97860561813516) (lf 1958079) (lf 1958079)))) (node (node (node (lf 73733) (lf 3522871) (lf 891794097328144404) (lf 73733)) (node (lf 90067113590792198824411146) (lf 819740897712504856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 963864884700430380) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 97863783145522) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 3309923) (lf 909818391442309158) (lf 1140973575)) (node (lf 92487031319406406334308386) (lf 95667980976156) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7852433429) (lf 981886979791339578) (lf 7852433429) (lf 7852433429)) (node (lf 1117027414004498612) (lf 127558314983528) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 13087637548) (lf 1098979471933669432) (lf 98966046916740)) (node (lf 101717107859607) (lf 11543248940) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 1004411577682149384) (lf 8389369885) (lf 8389369885)) (node (lf 16846250171) (lf 990910674404868104) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 113256140750883) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 13422559304) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040927463) (lf 105013293056020) (lf 16040927463) (lf 16040927463)) (node (lf 141304157634800) (lf 1098979471933243404) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 972868789983297572) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 14630469656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 892941) (lf 9150404814656219037748) (lf 892941) (lf 892941)) (node (lf 16175194345) (lf 1044940129259290680) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 3539313) (lf 118758665191466) (lf 1187857)) (node (lf 8929061901273685835922) (lf 7600833263271384809500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 136347495596096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 74774038544392) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 14631329882) (lf 1098999263142838332) (lf 31337759301653)) (node (lf 66524816023607) (lf 11677630510) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585320401457348640) (lf 105014366601228) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 114852675792889672121417788) (lf 909808493555515404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214830097) (lf 702640708586242064) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 136353804124246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040712) (lf 1004403882979688484) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244301) (lf 118760812396556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 972878685588095012) (lf 9740205143286557491204)) (node (lf 1433647) (lf 819754091852234776) (lf 1433647) (lf 1433647)) (node (lf 16174882961) (lf 9298059832039456702516) (lf 16174882961) (lf 16174882961)) (node (lf 16846332147) (lf 134155384815676) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422773267) (lf 3441021) (lf 891810590002561074) (lf 3422773267)) (node (lf 64325255864357) (lf 837755296893321244) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139083) (lf 9298239987019668127816) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 738665112927502344) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 1080971124496269356) (lf 1044953874362597450) (lf 14698127515)) (node (lf 67624059232299) (lf 138550545711156) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 6375833612) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 90167201529868) (lf 909407) (lf 909407))) (node (node (lf 1368227) (lf 102264245534736) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511622) (lf 810742496564248620) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449976939) (lf 105014501408806) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 127550597431308) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 828743699323617300) (lf 1138823)) (node (lf 10847144907794593103878) (lf 9297996761853464100880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906183) (lf 900814489111822380) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 97862910705714) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3318163) (lf 1098997067341004836) (lf 13624500363)) (node (lf 16174653585) (lf 131948912050200) (lf 16174653585) (lf 16174653585)) (node (lf 1089990970954113218) (lf 9150666024534118629430) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676543674628493180980) (lf 1098993770618060882) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 107214866432024) (lf 9002902921859335503928) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1080949679992766492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369947) (lf 74773166129160) (lf 8389369947) (lf 8389369947)) (node (lf 8389615675) (lf 945830694041911304) (lf 8389615675) (lf 8389615675))) (node (node (lf 87971467575444) (lf 927848738104918074) (lf 1044956067077619804) (lf 87971467575444)) (node (lf 33539064438813) (lf 13422362688) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241445) (lf 7248535564) (lf 15638241445) (lf 15638241445)) (node (lf 8658067569) (lf 990889780730806284) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 8560235087493820203028) (lf 2483200005)) (node (lf 102816082665643) (lf 85768349646872) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173398212802) (lf 9298276000423524368428) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 1098983324385181746) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3309929) (lf 801734196187250730) (lf 5301723143)) (node (lf 100617462112403) (lf 10469507100) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248672278) (lf 109956800512064) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 666607512983797768) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 13087703092) (lf 990902974870536252) (lf 1677910023)) (node (lf 135801968418983) (lf 117659287601196) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 1004418174752014344) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727732084845) (lf 8560280116893024223240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564833) (lf 131954482479188) (lf 1564833) (lf 1564833)) (node (lf 95509714816837451367415836) (lf 117661569302606) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911047) (lf 945860935041040404) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 14496006156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 7305676355290286866468) (lf 13355786375)) (node (lf 59926403964965) (lf 16912449560) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322848423038629232654) (lf 837768492375031860) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974505) (lf 108858027065404) (lf 1974505) (lf 1974505))) (node (node (lf 1224996691971784716) (lf 3309941) (lf 828760191998033970) (lf 1224996691971784716)) (node (lf 31339638579221) (lf 6641611578635998052380) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006221000) (lf 136347495694400) (lf 136354006221000) (lf 136354006221000)) (node (lf 2039929) (lf 7748299118475156291592) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 16107724912) (lf 945864780647383110) (lf 10330320810210796666888)) (node (lf 66524279119897) (lf 138550143057966) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 91265840758796) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 1044916484389896204) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 4362346521) (lf 819734300642705424) (lf 4362346521) (lf 4362346521)) (node (lf 1663171) (lf 136354072559706) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 122610043355172) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522835) (lf 1098989367538040844) (lf 3522835) (lf 3522835)))) (node (node (node (lf 900799099506311300) (lf 3457359) (lf 909817289648865316) (lf 900799099506311300)) (node (lf 11142112669538808283150) (lf 963869282075574296) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131955221397648) (lf 963869282075836468) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880243) (lf 1044943978019749958) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 3383707) (lf 9002956961756329164850) (lf 10403094675)) (node (lf 64325524299797) (lf 837755299040804892) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 981897974907617358) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283577) (lf 765686707470549000) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 107214061338670) (lf 9003002010946742485066) (lf 14698111115)) (node (lf 102816351084699) (lf 113261912113206) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 122608834625548) (lf 1925315) (lf 1925315)) (node (lf 2105591) (lf 118758396182540) (lf 2105591) (lf 2105591))) (node (node (lf 10773132750418740527108) (lf 9664462864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118210990497927) (lf 9297969755648862617644) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 860285396771553322) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 6789140490831622602772) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3227955) (lf 9002839851673342902292) (lf 1335435)) (node (lf 127005875298439) (lf 1134986279256588304) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638012041) (lf 8855337969871575646252) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 891810589130145842) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 3473761) (lf 7305676356389798494246) (lf 24740957921293)) (node (lf 131953073684624) (lf 109957605818392) (lf 131953073684624) (lf 131953073684624)) (node (lf 8929206034056095482002) (lf 102261024358458) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 14967046252) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840614172431630340) (lf 131954482479128) (lf 945857084065988664) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 981870487116922908) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 1004392885984198664) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 74774038937608) (lf 8255135803) (lf 8255135803))) (node (node (lf 120957017759892) (lf 1116999922454822970) (lf 120957017759892) (lf 120957017759892)) (node (lf 35738221977629) (lf 14630469696) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449944167) (lf 134155384815628) (lf 7449944167) (lf 7449944167)) (node (lf 8658034785) (lf 101159096745996) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074084997) (lf 3309885) (lf 1044953870738718740) (lf 11074084997)) (node (lf 129205167038635) (lf 12080021528) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 95663149285422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 891817741928415288) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745239183) (lf 3260781) (lf 972878685990748202) (lf 11745239183)) (node (lf 102816619585683) (lf 10469769244) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 1135017065582231616) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 828737101985054728) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 524323) (lf 1044950569250865212) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 136350985551916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 105012488142856) (lf 794719) (lf 794719)) (node (lf 70926889558077) (lf 9003056017858387312648) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1564827) (lf 1080981571400237142) (lf 1564827) (lf 1564827)) (node (lf 516155) (lf 14362001492) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 81371108990996) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 134148203708428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 6789203550022498926628) (lf 13355901063)) (node (lf 33538124849165) (lf 94562295316504) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714443) (lf 927840484519837748) (lf 16040714443) (lf 16040714443)) (node (lf 8255348851) (lf 122609640030268) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187983) (lf 3424633) (lf 9002839868166017318962) (lf 1187983)) (node (lf 64325524299827) (lf 810733699129049116) (lf 64325524299827) (lf 64325524299827)) (node (lf 16644776136) (lf 1135043453861691456) (lf 16644776136) (lf 16644776136)) (node (lf 70926621024313) (lf 666607518889443336) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3959660571) (lf 16912769148) (lf 1098997069622706246) (lf 3959660571)) (node (lf 136351858475188) (lf 109963242962996) (lf 136351858475188) (lf 136351858475188)) (node (lf 942187) (lf 122606955347980) (lf 942187) (lf 942187)) (node (lf 140754468896988) (lf 765702099425329164) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 6510092321) (lf 1116971880478343184) (lf 6510092321) (lf 6510092321)) (node (lf 696325) (lf 136355548954736) (lf 696325) (lf 696325)) (node (lf 136905372803273) (lf 1099000915631702052) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326229) (lf 1098993765584617484) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138699) (lf 3277139) (lf 1098968476816998436) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 1116991671687872536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 63228026200147) (lf 1135006070466052148) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 1098987173548294214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 3506559) (lf 1098997068280528946) (lf 14161207443)) (node (lf 101716973740181) (lf 927827290380304412) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 138546787385428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185305) (lf 6789203534629336137736) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 33537319477269) (lf 1080971124630487086) (lf 1044953874899468370) (lf 33537319477269)) (node (lf 855786745484361882) (lf 131953610063926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 115455096930316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056439) (lf 93462515236876) (lf 2056439) (lf 2056439))) (node (node (lf 88255274414894044026257412) (lf 774698305040252944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7896134315035445444742) (lf 7379535393577343860780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 122606955495466) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 8117306064141126238228) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155659) (lf 3162411) (lf 765693307761541140) (lf 155659)) (node (lf 1026919682631049378) (lf 6641611572038928285712) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047028807) (lf 900814488306450476) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 93465736896554) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033287691) (lf 3424599) (lf 972888581192892452) (lf 5033287691)) (node (lf 16040452263) (lf 1080963973643681816) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668972429395) (lf 100061195796534) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867093) (lf 122609103372362) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 878304191582781456) (lf 990893079265771576) (lf 1220629)) (node (lf 101716973625493) (lf 900805693824106524) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555817045) (lf 1117024657037197408) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 828737102253850632) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 1098993765584830546) (lf 85837127537679366701088780)) (node (lf 35738222026805) (lf 113262180548666) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 120959097602060) (lf 7852630117) (lf 7852630117)) (node (lf 2023647) (lf 93465736462348) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3359031) (lf 1098959680723976212) (lf 872488965)) (node (lf 8486322024707295297670) (lf 10469212184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7181393995) (lf 94564443127852) (lf 7181393995) (lf 7181393995)) (node (lf 16175194343) (lf 118759201955890) (lf 16175194343) (lf 16175194343))) (node (node (lf 80999653353768227677749252) (lf 3195235) (lf 972886382303821862) (lf 80999653353768227677749252)) (node (lf 63225878470707) (lf 136347495694360) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 9298086856935755857978) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 1098999268176199772) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 810733704834072708) (lf 85768349704220) (lf 990893080339775544) (lf 810733704834072708)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 1004403881100640264) (lf 8389369941) (lf 8389369941)) (node (lf 16846315739) (lf 909801898767892488) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 113262784577614) (lf 221199) (lf 221199)) (node (lf 33538661785629) (lf 113263120072776) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449927719) (lf 1004400583371014164) (lf 7449927719) (lf 7449927719)) (node (lf 17249050873) (lf 990893079265738764) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 9003001981259928535060) (lf 1543577607)) (node (lf 8633913991695816810658) (lf 13825064984) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7315480589) (lf 819754092523339828) (lf 7315480589) (lf 7315480589)) (node (lf 1657395039200723048) (lf 118760075100216) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706439) (lf 3457393) (lf 891806191956049962) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 6862963500321660567580) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 119852807913536) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 118756382703624) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 1597524) (lf 14496399420) (lf 14429905047)) (node (lf 31339772813337) (lf 11677466670) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 105013292728332) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 801722100888010764) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826959) (lf 136352529055840) (lf 1826959) (lf 1826959)) (node (lf 1564847) (lf 119861129461846) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 860285396368900132) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211529) (lf 108858899480588) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 828752495416639524) (lf 13745036271621)) (node (lf 11068532865973856059404) (lf 1135001672419213336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16174932169) (lf 1116991671687970868) (lf 16174932169) (lf 16174932169)) (node (lf 7718199347) (lf 7248535612) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 3219847) (lf 97863783120946) (lf 1812111379)) (node (lf 33538930286613) (lf 9297969746852769595420) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439179) (lf 981894676372734024) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554777) (lf 7305649318299359805448) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361555) (lf 981891932693938220) (lf 1098987168515063878) (lf 10537361555)) (node (lf 1531963) (lf 12080382004) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 101161445556236) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 118758261948428) (lf 1007727) (lf 1007727))) (node (node (lf 352291) (lf 94567664025616) (lf 352291) (lf 352291)) (node (lf 12027664488512367419398) (lf 6862999537914772619308) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1117024664621465800) (lf 1004413778718703654) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490077) (lf 1044956066809085964) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 972875385979420692) (lf 1204357)) (node (lf 1368103) (lf 819734301314039824) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1080958476085624876) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 860288695843356722) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 3391835) (lf 8117513238520078680100) (lf 13624270987)) (node (lf 11745468561) (lf 113254932676632) (lf 11745468561) (lf 11745468561)) (node (lf 12470512453668972421138) (lf 900819987475267638) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 112434676557187077582389300) (lf 1044950575089516626) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 29139004497941) (lf 1080971122617221136) (lf 972886383511781432) (lf 29139004497941)) (node (lf 828761849185206420) (lf 9150512887853136592924) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241869909) (lf 122606687084582) (lf 6241869909) (lf 6241869909)) (node (lf 9445854496202495295672) (lf 828737105475076104) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736230924) (lf 1135014320695902262) (lf 127557845221480) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564517) (lf 127550328922124) (lf 7852564517) (lf 7852564517)) (node (lf 9445859000902036996286) (lf 891810587452260364) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 909808495837659156) (lf 1409392645)) (node (lf 90068884532267570048622626) (lf 85766202163224) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120410416439435) (lf 1080958476085887020) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 105015306715186) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3342691) (lf 990910676418134054) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 98966515908636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879316) (lf 9298140900131284402234) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041812513980596) (lf 134153237332076) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966516703364) (lf 11678277678) (lf 118760543928380) (lf 98966516703364)) (node (lf 135802102669479) (lf 109962706092076) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 909832137216704520) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 1044953869933412360) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 113262784675918) (lf 1319067) (lf 1319067)) (node (lf 95507501207548606221221916) (lf 131954818023496) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16577798375) (lf 122605479100436) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 108856349261836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 747687705345048612) (lf 9597689991)) (node (lf 1417261) (lf 786456) (lf 1417261) (lf 1417261)) (node (lf 1495254456089526284) (lf 9297978767246163886132) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1974511) (lf 105015709368376) (lf 1974511) (lf 1974511))) (node (node (lf 9346855575561) (lf 3424627) (lf 990885383758381098) (lf 9346855575561)) (node (lf 1482805) (lf 774704903452196892) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 138546787287104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 1098953083653816328) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619751945) (lf 1335392) (lf 127550597431356) (lf 18143619751945)) (node (lf 66524279136281) (lf 117659421818926) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 90166329114636) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792886373586534460) (lf 945837291111350284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346525) (lf 9663873040) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705601568) (lf 138552827412566) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004680) (lf 122606552842276) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375377) (lf 990902974870536204) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205143287027277828) (lf 3391821) (lf 8117396144929766834212) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 837768490630152216) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107815112) (lf 927840484922605620) (lf 16107815112) (lf 16107815112)) (node (lf 16443662547) (lf 1004413780866187334) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 3506557) (lf 909824988512075826) (lf 5570453523)) (node (lf 64325255864341) (lf 7379535384781250838556) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733373595) (lf 9298276015816687157320) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775325369) (lf 9002749773083725561864) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550627475) (lf 878301994572759086) (lf 118760812675146) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 102266795671606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 14965768204) (lf 1892547) (lf 1892547)) (node (lf 909375) (lf 828753594659684364) (lf 909375) (lf 909375))) (node (node (lf 1400995) (lf 9664200720) (lf 1400995) (lf 1400995)) (node (lf 118211393167559) (lf 8043591158634331406380) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 91266713640998) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 1099005860212703244) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 7748461254658811691028) (lf 1204359)) (node (lf 10847144912192639614982) (lf 79170474868752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125705) (lf 7896107278036934131756) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211051) (lf 122607492366386) (lf 7584211051) (lf 7584211051))) (node (node (lf 909820593553129611) (lf 3375457) (lf 990882085223497764) (lf 909820593553129611)) (node (lf 11678351504) (lf 136347495432216) (lf 11678351504) (lf 11678351504)) (node (lf 981902380672499858) (lf 900822184887844922) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187076642734132) (lf 1099000918718709842) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83417800140907063963435012) (lf 113262784528408) (lf 8117477220718175928376) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 1116978477548601372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241869853) (lf 122604673400840) (lf 6241869853) (lf 6241869853)) (node (lf 8255332443) (lf 118756383096840) (lf 8255332443) (lf 8255332443))) (node (node (lf 990879889489084564) (lf 963877535123947578) (lf 1098999263142969436) (lf 990879889489084564)) (node (lf 68723570860077) (lf 13825065024) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 14966161420) (lf 16443547813) (lf 16443547813)) (node (lf 8658067553) (lf 1044932977064558604) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 172037) (lf 3522875) (lf 945837292856688660) (lf 172037)) (node (lf 96218878664843) (lf 1116978477548142616) (lf 96218878664843) (lf 96218878664843)) (node (lf 981897982089117834) (lf 810743594733699118) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 1099000916571226162) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3342697) (lf 8560090984400371990570) (lf 5301985295)) (node (lf 133602945179827) (lf 109961632350236) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248573974) (lf 109957605818432) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 738665108095467528) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 13087719478) (lf 111057922768956) (lf 3691192343)) (node (lf 135801968320663) (lf 119858310889516) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297944732) (lf 122610043125768) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727732084797) (lf 990866692060708872) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1826977) (lf 138551552344148) (lf 1826977) (lf 1826977)) (node (lf 95509714830349899516968988) (lf 13825212494) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911015) (lf 122610043224084) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 120952453562380) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 972870989006585892) (lf 11208351879)) (node (lf 33538124898317) (lf 810742494416699416) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920488879339945998) (lf 837768493180338228) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2105585) (lf 122608834625596) (lf 2105585) (lf 2105585))) (node (node (lf 1224996691971784712) (lf 3342709) (lf 7305739413381651562546) (lf 1224996691971784712)) (node (lf 64325255864371) (lf 783712101364776988) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564376776) (lf 138546787385408) (lf 14564376776) (lf 14564376776)) (node (lf 66528440295481) (lf 972858892499451912) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330428900450345598996) (lf 16644333688) (lf 990910678565617734) (lf 10330428900450345598996)) (node (lf 66524816023577) (lf 100067638165556) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 122606686879756) (lf 942181) (lf 942181)) (node (lf 140754468946164) (lf 81371108376588) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 6509830169) (lf 79169132363792) (lf 6509830169) (lf 6509830169)) (node (lf 1728707) (lf 16107044960) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 1044940127917113380) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178773) (lf 118761349333004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109960357789828) (lf 3490127) (lf 118758262145060) (lf 109960357789828)) (node (lf 11142328850567594852390) (lf 981883680853491736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16107765904) (lf 981883680853753908) (lf 16107765904) (lf 16107765904)) (node (lf 16846315731) (lf 108864469827654) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 3408255) (lf 990910677223440434) (lf 12013707411)) (node (lf 64324987297813) (lf 9150422815860589019164) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 1135024762163740756) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641238745) (lf 7305676339897124077576) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698373275) (lf 963877534318641198) (lf 1044946171472969802) (lf 14698373275)) (node (lf 138001260109995) (lf 12214501430) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 111063492804620) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 91266713174028) (lf 2105583) (lf 2105583))) (node (node (lf 10773348927599370608674) (lf 136349106503696) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023109831) (lf 819749694476828716) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 860288695306485802) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 738671706776043540) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3277107) (lf 909808493555843092) (lf 1597579)) (node (lf 819750800901554310) (lf 79171280338960) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874296258696) (lf 9298059827641410191404) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449927759) (lf 1004411580500721714) (lf 7449927759) (lf 7449927759))) (node (node (lf 1946296333) (lf 3490145) (lf 765703203366191142) (lf 1946296333)) (node (lf 16107552912) (lf 113255335444504) (lf 16107552912) (lf 16107552912)) (node (lf 6241820755) (lf 1080966172667019322) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028069) (lf 134155385634932) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980840616371454885892) (lf 10469269532) (lf 9002956965054864048184) (lf 83418980840616371454885892)) (node (lf 30239992635415) (lf 9298140883638609985564) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555767837) (lf 1004393985495842824) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 972886380290555912) (lf 16980599027) (lf 16980599027))) (node (node (lf 270363) (lf 1135014320964337722) (lf 270363) (lf 270363)) (node (lf 68723839311925) (lf 786496) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986815079) (lf 1004392886789505044) (lf 7986815079) (lf 7986815079)) (node (lf 8658034753) (lf 891813885987192844) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074183301) (lf 3326269) (lf 118757188796436) (lf 11074183301)) (node (lf 129204227498123) (lf 12214255640) (lf 129204227498123) (lf 129204227498123)) (node (lf 761931) (lf 900815589428756526) (lf 761931) (lf 761931)) (node (lf 13577380161132323242088) (lf 1004411580903374904) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3211631) (lf 828755797172748330) (lf 13892722831)) (node (lf 133603213631667) (lf 131951865233436) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 113255335444544) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 74770817318920) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 1335360) (lf 115455969345596) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 138550008840236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 74774039224328) (lf 778331) (lf 778331)) (node (lf 70926889492541) (lf 1098953083654602760) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1826971) (lf 119859854442586) (lf 1826971) (lf 1826971)) (node (lf 516151) (lf 786516) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 122605479493652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 909835981346619404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 801730897652367396) (lf 13356032135)) (node (lf 59927477723173) (lf 900814488306286616) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893197967) (lf 98961684168756) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 14496292924) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 3449251) (lf 891810587452342322) (lf 10805715081)) (node (lf 29140480991253) (lf 7379508363183486566428) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 109957605916744) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 9002677715489687502856) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107144219) (lf 16913031292) (lf 8560280150977884684358) (lf 6107144219)) (node (lf 136351858475188) (lf 113261777895476) (lf 136351858475188) (lf 136351858475188)) (node (lf 13060808272824844976162) (lf 105015306240012) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1056891) (lf 828752495148040204) (lf 1056891) (lf 1056891))) (node (node (lf 10805813393) (lf 85771570872336) (lf 10805813393) (lf 10805813393)) (node (lf 1459221260487163908) (lf 138554572243056) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 9150666052579048063176) (lf 1004400584578973734) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424537) (lf 120960775323660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1812045835) (lf 3342675) (lf 972886382169604132) (lf 1812045835)) (node (lf 11745452199) (lf 1135006070465789976) (lf 11745452199) (lf 11745452199)) (node (lf 50033483997203) (lf 1080962874132398132) (lf 50033483997203) (lf 50033483997203)) (node (lf 2007157) (lf 1099000917913403462) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 10939924496) (lf 990889781804892210) (lf 12013756563)) (node (lf 134702591025331) (lf 85767544635420) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 1135039055815114836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 801715504489578504) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537050976269) (lf 878304193998700596) (lf 118761349546066) (lf 33537050976269)) (node (lf 1126004372998078634) (lf 136351656640566) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315726437) (lf 122609640030220) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 891806189405683724) (lf 2056431) (lf 2056431))) (node (node (lf 99517413499013) (lf 774698306382430224) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 7600896322462261133356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1126030764498567338) (lf 1004411579963850794) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162407) (lf 9002749779680795328532) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3244331) (lf 6789203541226405904404) (lf 9518673074317735018500)) (node (lf 1026915284114751620) (lf 6862999522521609830416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 927836086473326636) (lf 4899528713) (lf 4899528713)) (node (lf 8389533805) (lf 122606955888682) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885902347) (lf 3490135) (lf 8117477209723059650596) (lf 2885902347)) (node (lf 16040452239) (lf 1116992771199516696) (lf 16040452239) (lf 16040452239)) (node (lf 12470404365078758055954) (lf 100062001102902) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 68727597867061) (lf 1098989372571549770) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944596496403) (lf 963877532305375248) (lf 1044936275599523896) (lf 15944596496403)) (node (lf 134702591025317) (lf 9298059818845317169180) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321755) (lf 1135039055815114848) (lf 6510321755) (lf 6510321755)) (node (lf 9445854497302812229816) (lf 7305739390291907379208) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280084) (lf 981891933365026870) (lf 1044956074325377116) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 12482936890) (lf 35738222026797) (lf 35738222026797)) (node (lf 893029) (lf 120952655151116) (lf 893029) (lf 893029)) (node (lf 2023615) (lf 1098971775351734284) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 972886381095862292) (lf 1409359877)) (node (lf 1400875) (lf 783712100156669976) (lf 1400875) (lf 1400875)) (node (lf 6107521035) (lf 1080958476085788716) (lf 6107521035) (lf 6107521035)) (node (lf 16175194319) (lf 122610043469874) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3228003) (lf 891803992932794406) (lf 1171471)) (node (lf 63225878437907) (lf 1117024657037197336) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852499029) (lf 1116994970223018042) (lf 7852499029) (lf 7852499029)) (node (lf 9298276040563618513076) (lf 127556167499880) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85771907383428) (lf 1135014318951071772) (lf 9003002001051137835064) (lf 85771907383428)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 122604673794056) (lf 6241820701) (lf 6241820701)) (node (lf 16846315707) (lf 945830695786921992) (lf 16846315707) (lf 16846315707))) (node (node (lf 516123) (lf 963883583041880142) (lf 516123) (lf 516123)) (node (lf 68723570810925) (lf 13422461000) (lf 68723570810925) (lf 68723570810925)) (node (lf 7986798663) (lf 860288693830090772) (lf 7986798663) (lf 7986798663)) (node (lf 17249050865) (lf 1044936275599491084) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 1044916484659019796) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 688152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 893021) (lf 819754093865517108) (lf 893021) (lf 893021)) (node (lf 1657395039200706664) (lf 122610043519032) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892968591) (lf 3482023) (lf 909820590465564714) (lf 13892968591)) (node (lf 8929043885775664726162) (lf 774704902110019612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 6443139136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 990866690986311688) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 14362001443) (lf 134154915053628) (lf 963870385950048390)) (node (lf 66524279136309) (lf 109962840309806) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 81370235961356) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 828743699054886924) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627507527822) (lf 138551552344160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806208975238779568160) (lf 14362083414) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642313) (lf 1004400584444756004) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293449) (lf 1098987168514752524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 7305739405685070168100) (lf 40133852274697)) (node (lf 11611234469) (lf 810743593928343576) (lf 11611234469) (lf 11611234469)) (node (lf 13893181585) (lf 1135006070465888308) (lf 13893181585) (lf 13893181585)) (node (lf 111830139851395719213236274) (lf 14966161468) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422724115) (lf 3391869) (lf 1098976173398392882) (lf 3422724115)) (node (lf 64325524332597) (lf 819740898383806492) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139091) (lf 1080973869248675912) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554745) (lf 972867688592605192) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361547) (lf 94568939520044) (lf 8117513259410799607882) (lf 10537361547)) (node (lf 33539064487979) (lf 131953475846196) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 122607894986764) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 990882084149297164) (lf 1007711) (lf 1007711))) (node (node (lf 417827) (lf 98965710602256) (lf 417827) (lf 417827)) (node (lf 12027736546106405347334) (lf 810742495222071340) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117024664621449416) (lf 1004418176765280294) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522845) (lf 120953527566348) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 801722104780570644) (lf 1335429)) (node (lf 30239724199943) (lf 9150404794865009737744) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012103) (lf 1116987273641459756) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 1004403883919212594) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 3473755) (lf 1044953871812460580) (lf 11476885643)) (node (lf 16174669997) (lf 5637668888) (lf 16174669997) (lf 16174669997)) (node (lf 133605361377491) (lf 9150485880549023481910) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582258228) (lf 115455969452114) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46731190542357) (lf 1597464) (lf 8560181064089500958776) (lf 46731190542357)) (node (lf 1098979476296319140) (lf 981870486714220572) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 122608834625599) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 9002839845076273135624) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 102265520652346) (lf 1099005866923688040) (lf 121506572230805)) (node (lf 33539064504349) (lf 136351925076026) (lf 33539064504349) (lf 33539064504349)) (node (lf 827429) (lf 127558314950668) (lf 827429) (lf 827429)) (node (lf 2105473) (lf 909824986230177804) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 972892978165727252) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 927827290380009496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509461643) (lf 1116987273641721900) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 97863783407666) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3178857) (lf 118758396756006) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 100066027552796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1135009369001033786) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748852) (lf 134148204101727) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1237015) (lf 13087653934) (lf 1044943972181000252) (lf 1237015)) (node (lf 135802102669463) (lf 113261241024556) (lf 135802102669463) (lf 135802102669463)) (node (lf 16913244378) (lf 1004413776705437704) (lf 16913244378) (lf 16913244378)) (node (lf 9298289549712696230074) (lf 118756383490056) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 119859854393428) (lf 1319063) (lf 1319063)) (node (lf 95509714830349899919687724) (lf 136352864600136) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15638257863) (lf 1004411578487455764) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 111055640952844) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 6789167521225479897124) (lf 10134560903)) (node (lf 33538124898341) (lf 16107044888) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 837768491032854580) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 1098983324787834936) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 1044928579286925354) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 774704904257503260) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 1080983764853276736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 6051198663690790535176) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338296188949) (lf 1597536) (lf 134148204101692) (lf 31338296188949)) (node (lf 35737953542169) (lf 11677728814) (lf 35737953542169) (lf 35737953542169)) (node (lf 12987084341976450695200) (lf 122606552645644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245789) (lf 118757188075532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830173) (lf 774698303697911824) (lf 6509830173) (lf 6509830173)) (node (lf 11806492703664705568800) (lf 14630518874) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044872) (lf 1004411579561197604) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457297) (lf 1044946171204288524) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79174032212100) (lf 3359055) (lf 828752498637864996) (lf 79174032212100)) (node (lf 61026049810471) (lf 98960341893144) (lf 61026049810471) (lf 61026049810471)) (node (lf 13826064528) (lf 8043708256622689763380) (lf 13826064528) (lf 13826064528)) (node (lf 16443662515) (lf 1004418178912763974) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 972892980178993202) (lf 82814444134824463330082835)) (node (lf 33538661720085) (lf 7600896313666168111132) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139035) (lf 113256140800078) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283625) (lf 972868788104249352) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111123) (lf 878304193596047406) (lf 1098997069891141706) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 12214337590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 108864469516300) (lf 1892515) (lf 1892515)) (node (lf 115457138689183988937637950) (lf 91263491948556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1466531) (lf 9664364560) (lf 1466531) (lf 1466531)) (node (lf 127007486189767) (lf 810742497369554988) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 122606687453222) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 134148204101644) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 972878684514353172) (lf 1597575)) (node (lf 100617059360903) (lf 79171280175120) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143177) (lf 8043681230626878980140) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 891810587452366898) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957195) (lf 3408225) (lf 1044925280752042020) (lf 1140957195)) (node (lf 16107552940) (lf 138546787123224) (lf 16107552940) (lf 16107552940)) (node (lf 1089988771729391762) (lf 927843783054721082) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 14497079404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980732527781374738436) (lf 119859854393368) (lf 909828287046959160) (lf 83418980732527781374738436)) (node (lf 1098979476296204436) (lf 1134992876326518812) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718605853) (lf 860268901815189512) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332411) (lf 990866690986704904) (lf 8255332411) (lf 8255332411))) (node (node (lf 120957017759898) (lf 107214866743354) (lf 1099005860212736104) (lf 120957017759898)) (node (lf 68723570860061) (lf 688192) (lf 68723570860061) (lf 68723570860061)) (node (lf 134155989721252) (lf 134153237331980) (lf 134155989721252) (lf 134155989721252)) (node (lf 8658067521) (lf 97863783038988) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 303109) (lf 3178813) (lf 9002956945263654748180) (lf 303109)) (node (lf 129204361732267) (lf 11543085080) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053955576127045770) (lf 900815587818078254) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 105015708975160) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3178861) (lf 801734199408476202) (lf 9731956875)) (node (lf 102816485367955) (lf 10469670940) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748167) (lf 1080973869248479296) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896983) (lf 765686706262343688) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838675991) (lf 12483584058) (lf 118761349333052) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 11543511084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16913244316) (lf 990896930509520904) (lf 16913244316) (lf 16913244316)) (node (lf 68727732019261) (lf 9003001974662858768392) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269911) (lf 981902379597906006) (lf 1269911) (lf 1269911)) (node (lf 1564735) (lf 136353267253326) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 990896931314827284) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 127550328635404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 8117333094534983532580) (lf 13355835527)) (node (lf 59927477723179) (lf 819749693805658136) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322920488879339913230) (lf 9297996781644673400884) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 111057050353724) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971768328) (lf 3252619) (lf 972878686527619122) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 6715425576528734748700) (lf 33538661834789) (lf 33538661834789)) (node (lf 16644776150) (lf 1117024657037197376) (lf 16644776150) (lf 16644776150)) (node (lf 70926621122665) (lf 8117233999950018412552) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345598984) (lf 16644595832) (lf 1044953874094161990) (lf 10330428900450345598984)) (node (lf 136901614297269) (lf 102266661453876) (lf 136901614297269) (lf 136901614297269)) (node (lf 942183) (lf 105014769303564) (lf 942183) (lf 942183)) (node (lf 140754468946140) (lf 1098959680723648524) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 4362346513) (lf 79170474541072) (lf 4362346513) (lf 4362346513)) (node (lf 696393) (lf 16643981408) (lf 696393) (lf 696393)) (node (lf 136905372803301) (lf 105014367191076) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277077) (lf 990907372917112844) (lf 3277077) (lf 3277077)))) (node (node (node (lf 109960827576454) (lf 3162451) (lf 990882084149493796) (lf 109960827576454)) (node (lf 11142328850567594852366) (lf 98962489376792) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 98962489638964) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 108858899685446) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 3441023) (lf 1044953872751984690) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 9297996768450533867548) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003407790235) (lf 119853210615892) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238713) (lf 8560054936911655288840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618171440365453450) (lf 981891932828155950) (lf 1098989367538319434) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 117659958689846) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 111057050353676) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 801734195516096524) (lf 2105567) (lf 2105567))) (node (node (lf 10773348923200854310916) (lf 138548129792016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211393151111) (lf 9150404810258172526636) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 105014769451050) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 7748371182666264117268) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335443) (lf 3309875) (lf 118757188403220) (lf 1335443)) (node (lf 1035927981531652258) (lf 1116971880478834704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 927836087681400876) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 909832140035276850) (lf 7449731119) (lf 7449731119))) (node (node (lf 3020038157) (lf 3514795) (lf 828753598149492774) (lf 3020038157)) (node (lf 16107536528) (lf 119852807913496) (lf 16107536528) (lf 16107536528)) (node (lf 51132995624981) (lf 1116994970222854202) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028021) (lf 1044956072647655516) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 83418980840616371656237060) (lf 13087506460) (lf 1044953873154637880) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855654) (lf 1134992876326617116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402717) (lf 860280996443275272) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 8117459179931387346952) (lf 16980599019) (lf 16980599019))) (node (node (lf 270359) (lf 5637668899) (lf 270359) (lf 270359)) (node (lf 35738221912093) (lf 16107044928) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 1004393986301149204) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 909828284765110284) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 90169886703749) (lf 3350935) (lf 1098997066267262996) (lf 90169886703749)) (node (lf 129205167055019) (lf 12482723864) (lf 129205167055019) (lf 129205167055019)) (node (lf 893003) (lf 927837187193028654) (lf 893003) (lf 893003)) (node (lf 13577380161132323242088) (lf 909832140437930040) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3285391) (lf 118758664798250) (lf 11745222795)) (node (lf 133602945163411) (lf 136349911810076) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441649815) (lf 1117005965339246656) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 891787497707765768) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 1597504) (lf 1098993765584617532) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 98967723868206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 122604674187272) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 738671705165299724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237135) (lf 1080983770423492698) (lf 1237135) (lf 1237135)) (node (lf 516143) (lf 16107044948) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1098983322371915796) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 118760543928332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7305712384087305895972) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 927836086473162776) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 981883680853590068) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 14967046204) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187977) (lf 3506553) (lf 118759201669170) (lf 1187977)) (node (lf 64324987412517) (lf 810733700471226396) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694811) (lf 1080973869248577608) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259515448) (lf 6272631650169745866760) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959644179) (lf 878297596391964716) (lf 990900776921169990) (lf 3959644179)) (node (lf 136351858475188) (lf 12080283700) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892581) (lf 97862910623756) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 90163980304396) (lf 1056879) (lf 1056879))) (node (node (lf 10805805200) (lf 6641530507245635469328) (lf 10805805200) (lf 10805805200)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 1004403883113906214) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490073) (lf 127557845188620) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2885787659) (lf 3424597) (lf 8560181053094384680996) (lf 2885787659)) (node (lf 11745452175) (lf 100059853537304) (lf 11745452175) (lf 11745452175)) (node (lf 63227623530515) (lf 1135006070466150452) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727597867123) (lf 1044946177043005514) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 13087408144) (lf 1044932977333436466) (lf 14161240211)) (node (lf 99517816152213) (lf 85768349941788) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 981902372954128470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956054201) (lf 972875385174114312) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129237020685) (lf 878304194132918326) (lf 1098997070428012626) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 138550679928886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 14497079308) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 945849385739436044) (lf 2056415) (lf 2056415))) (node (node (lf 125906229502117) (lf 774698307187736592) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 837764094328520748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194667) (lf 1004418177033715754) (lf 7584194667) (lf 7584194667)) (node (lf 3211559) (lf 747678906030800916) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p33767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c2a6819f09651f9e42687e6a55f076c93f52ad82c21c6c23c84e0a5571c8c1be52a9847e0df22a8c53b0aa14a9e2a284d2a54b16c42f15187a07612a48c352a38c4a188c2bd52a19132236e46e88daa53f14ec0e7851d0a994a7694e8a41069628f294ec355069a2dba94dc90f06aa24fa94bc91f127e253c94b8938a53307345c38bbd252f0e2493f4f179e2e4a5c0c081831d654a5e76b817d1d8d4a562d885de9e2f3b4475e817f1e2d4a4e028803900dd4a4613e82449fa710fc2258fd2a30741142519182a51f00d408d928d900e0f7224bc679092d2df65be8a50a517059c0c952898f4e1d52943cdc109463a5289fd025094644fa24bc101092d4a163d39211199615ea941c41d08b21002940cfb109463d2293fc53b0f46153490b83cca4fb0f4c2fd857aa4f715b400b822286ff0f041bf527980760144037480d907e20325becba106922df293bc0f7093149d6008801700dd49ce01c812724e30054037526f8a8a135a936c171070149ae0288222a4d3150c2a28492999716e42da878c994f08cc1be42ad83ce0ab258acb15194e0e24665526787aa03dc24b508d8e460dfa7fbd08d1fee12747fd508d8952128c84652118f4e4842932c3d5092d498e2cf80490b9a01ac930c8b30f8f224c3e3525f83d616c410f438187820e0292ec3c10e460e0292dc169032d49662fd80930491082e0f485950602082a92bc5810b994956318862d0af5455e0f2807f045d3f9e20e845f08013f36205840722ad31967d181511e9d29ee53d8c65087e3f9a632c43d14f5312e205858107b929ee7e884471f9929ae1a38a6b14f631141aa8c4a94f70d241a68c6494d70d1c53d8a6b069629ba092c03d0249494e3bd87710e1549463c98748a49f0794044822e90af224c42b48118b2a1a9a3ecc8930fb11946328864b0f19201e42c87db907e1f6a400c44708923b2a3e7c5690ad61cba3e0c5610ac61cba0acc5bb0f8104e60ec879f0a76186c1df80ad06ca225444d88f3118e1fa440888f10f9e2314926827901a603543218645044e1684023807f004a17bc2be822f1016201c44988d70f72229c40080070aba085409c86b903561dbc0ac870f0701493630d83bf015a09da461c8e711d2230a925c7970795153e29d879f0a9d48ee0f4830b247546f60f2865f06ce0aac8de822ca493205c3ea5247a4521e943c6524587a2151c2a28400a4871bac37e878ca4830a2c04680c7086d205e4718816a47f182c3038c30a47b07a4182923b807a082291cc10109350c861de8320a46f1f14428521587724852110c1eb00ba0a1411042bf80462a5415f833aa46b05ac0b38434a4671514645802302ca071a918c841245f23cc408522d8a76153c0c2922b912e1f8e47487e2a4531c7c38e857aa44f07ac11047c183d61f02912c5f7086e10cc00d87250af5488e2c886f70bbd4886390852d0ead487e0ae84e2a43b186c322521b8a5a1d6290cc53b03b648542a792179092227644f889ca42b076c1e7521387821cac908c6230f19483e2a183c10e5a1e32906c67902020b1a0cdc6690af61b0c3554199833206b40cd520b85c212ac904c0e70239481e2c181f8a40b16a402583e8a40707dc900c06923ff1fcc3e2c8e50f8947e68fc8fa28e1b1c8c3c647098e1a1dcc38451fd8f5e213a8fdc0df00dd47e6130910290a7214c45cc8d7117147de3a08692a3eb094c0fb51f3a242112c7d147b78f6e234434951f18da2051419d51ef81be01ca8f6c7f103ed47ae33b872d059147a625280e90239479e2c682f503f5479636881450995478e0e781ab0a9a1fa44798894a3c304748efc7f70faf22fc3eb51dd8dc61bbc3c6412d826e1acc0ab86e10fbe227c46f41298b26081203cc12d001a04a203bc079001201da8edc4170bba476637486fb0f1947561e991d4a3af03cc09251d58bf6024c21b51d38e560df2079c0f301e2071a8e6c5cd0ffb47343fe50578a8e18cc231475b84ae415a3acc7590ee21d6a8d8c1ef060646c2432c80310c3224c430485b91c621923d7c7af10b5474607a812aa39f216c8e6c8e3115d2016471880490f71edc43d48b18b3e0f9a3d9c7b31161472e07b8126a3930064093481d8f6e207242ec7b310b9080e0f483050405471e2c98206a38b103c2f047ff91ca1ffa8e1c6530bc121a60f482028f771eec43451c18f321b7a103c1e9040d46fe47187fca37b206c8ddc8d7100d46e60f4820aa36f035c8dac89b2367231c3e74c8b827e050c0114a95828204f40114a878e4205ac27e4a7f815a03523e0c05d04450f361dc83cc8f7f186c3cf853d015a07642a7889511361f043df888b0f9e231427180d3088a190a357c08b04fe092a354c6af0ac61aa21a3ca87152a0d4c1a38a7e952b2a1c645834515292a1e1a88343069e2a1a8d8c0f50cde0b1a8d7c1af036e065a88ac449088244528d6c16702d610e288bc4410896445a8d5c7790eee063c0c881c6a34f06c40dc81969f6b3ed47dc844922913ed622584471f694696202840b1e3907de0f081f6a34746948d191a720f60b4487351a98ef21dc411c8380a34b469417382cf05c6418a8d3c2d505d641728d1d1a3234b469416d82f120b5469683882d721b5468e83290d305be442a8d0c7790eee467e02a8059038d46768cd8fe1089246228cdc44b088e3f728ccc1db0795) (ReplayFast.packedGroup 6 0x4cd605a8456a6670734291927ea6631cb4280532f8d7e04ec25a53058c324c12996c3cd262a034a995d31b11df232c32147e78e961f9c47753299f02097c865532782c2138a992c051244d4c8e2d89226a6431e5c1e6531f82d613fa98ec5bb07fd4c5e3c9931725851d7e91782768c8f043c0c346418c8e1d7c320531b839a4c6298bc897113622f445f9316a6331e841e653178e961d9432153158fa22122989c1db26231e8c1e6930f90924c3644e8550a6171e8c1e6530980760822983c89d10294c160578454a60746cc06a5301917e191297fc15b031148ae0c4922b25d5232e42588caa5fb1eb442752fb80764a4297cd2f30aa11f7e3ef8848a5ef11e427052f5a5d64bce44e88c88f9b21bc3e652f181be01da977c61f04f14bb643d8854a5c71c4427052dba5d64b263a592b1917a225a956c849113a4baa954c80d0fd54a6e01e92918b260822942c7bd112946de0ec809f236e4baa941c04d009e071a931c7b90fd1492e8db92c2a48306ac454522d802601ba912c58b25a9487e1f684cc919b1c444665219807621a2908c7952417148c9754835906a2282903c1010cf20b2209cc3c10271480e0f59284a3cf0f4c94142bf87860afa8f1c53b23c51efe28387bea37b07ac971419f8d66067a8ccc40924c5329e0e7922c98970b6c8de4b7d87a6490253fc029240523ee0f592c88a9b1e6c2a648f98772486247bc3c125b523d62a192b091e714f495648f1878a4aa2474c02b1895239e38f921091cb4a6c4ab48e383d64a4246ec3c5194d235e94e8b7c91a30ee492548cd8a7a487a463c03323cd23160f09206913f0f4c9124893806a482a154c1e7055107ce0f081f2879f0ee41e74277877e09da116c1e5045908be0f2822e84630794118489183ae29fa191c3bd064508560f182148427078c1094279877e09e2139c3bf04e50c7e1de831e84f70efc13d4275877e09d20fcc1e103f107d60f081f48457079411541fb83c207ea157c1e7055d0aae0f382aa909b0ee48cc43cb87720f2a1e4c3b907910f1e1dc83c689c714f427144558a8211523f0c84d0fc103be42680ee909721344254835909a20d2415c84d105506ae44f81aa8fcb227c3f24875913e21d241fc89f11211f4644f87d08fbf227c3ef4007907e001a41ec83f10791fee41f87fa8f9320fc3e44821907e20823dcc8930f7122fe46388c490e7231c439466791ba199a43fc8dd10fd208e46e8822910b237444248bd91d2239a446c8e9111921b6474886c905f23a4417480f91d2203a452c8f311491ef647987bc911723cc445488191e62202437c8f310dd20b6479882c904b23cc4124163917e058a456c8bf11a120e645f88388f97235c3e5462191ca18823f6c8e30fd91eb647187ac90ef238c43b476f91f21dba455c8f50edd22a647d876e914f23dc3b748a591e21dba333c8cd0ccd188645e86208abb22a42ae48a3914e15723f7c8a50ab91fb6451855c8fd722b42ae47e9915615720d5c7ed03551f863f781aa8fa71fac0d547bd8fd206aa0b1c7e102c503be3e980ee800f1ef400347b98f72001a3dac7b5000d1ec63d880068f5b1eb4003437187760dc21b6c3bb06d90dbe1dd836e89c314f427044b38a7e12ca258c53f096112d629f84b488a7150422944518a82114222bc54108ad4bae29d854c8a9314ec2a4454b8a76152a966c1ed25994af60ed92bca5570f04955526b83d649aa93ec1ed24f942361e0908ca4ef0f5493b52c383b2153a90ac7a32429493e2f8924ea46b0f4c91a52398cf248e28f5c1ef23d504a60f48128a3a70f048e94a878a5a2a1a101c03d04050a2e1e2828a841307a4104420583d20812231c54708c5090e0f68242848f07b4123424583da091227cc54309f110ee1e9843a886b0f4c21a443387a610ca19cc3c306710cf61e1833c867f0f0c19f449387aa124a1c1c3c107050df61e0837c86f70f041bd422383d6088a10fc1eb043d08960f58224849307b412446af83da1aba161c1ef05850b1e0f782c689370f5424d449587aa125210ec1eb04390ffe1e883fe899f151426744cd8a8a1332265c54509950cde1e1833686770f0c19d42cb83de0b2a162c1ef05890b260f782c8849707b4125440187a210021fec3d107f90fe61e883f887f70f441fd443787a610da21cc3d3087112661ea8498898f151426344c98a8a1322280c5430a0113f62a184fc89f7150c27d44ff8a8613fa8d6c3d3235949ee1e892c2a4d30f54934525983da49622bcc57924f548ee2ca923aa3cb15148f2520d83de48328f8c3c323e14ba607382ad24920472973c15525cb22643eec8dd0fb94b8e0ac82230b621072110c5bb04414b8628d92aea5bf00d41ee52dda51a0472443c829113e221a413c8dd104d4b6e119837aa5b305a40c952d7843a087c004855f04114b5634892d387ba4b4642b88d2a59f039c94752cd84fe022c12352cb8fb2234a964c0550186489a963c5b90b621c12962c05100ba1072961c05d0b761002061c0c3017e008a960c0110aca081a95fc56d002e489a95ec53b0f4615328d4c17123514ace3d1851d021e4a7c91592b2a5771284255902ea5732e4c521834916e1125e1ea8496a56f0e7c28e92aea56b07a401d926b0abe081a959c1cd0712056c0c352b182e602dc0e3419f8f3614fc95684791116223447988e9112a)) (q (ReplayFast.packedGroup 6 0x163c6ea4d1f9a3e3542a36c317061e51ae1e083c328d303d416554638c6e172aa04c4e509252d56a048b54a59f12ac9674dc5806e37140fc53f5806605449fa5405801200540955355878650126e2c7f30f665082698d34103f134b61e083c3078a4d5410e4d1f87820f0c1e28d1f1a5a34c46e29355802a0b2c8fac56b043d37de9aa81f89b8b0f0c1e2821c9a6f01240a8806a9a6351541e183c51c323714716821d1a6215a401b83c1078a004c028824b1a4237cc9aa91f49a630f0c1e2821e9a3f347c696cea70896362a68fcdf71a3e4ffc69d4d1f887e34b4a338d310bde347a698c43f1a5a518c3328d309a5b4ffc6964d3187860f1410e821f27fe004c2b48d31087213942238d36a8c710fca3181e70fde2174a2a83c3078a087410f93ff0082004c2b48d291a5a10dc202844f1161518ea2a83c3078a16642cf822500a234a268fd3ff1a3d37dea2a8df71cea51542258d6e9bef37dc6eb844b1a954d56015844b087e4d526fbc02928c651a4225843f26aa23140fb82d704a637da9aac59f081201243f887f90fe61ebc3e387b3116201ac03485cb03a202bc31c9354a8d300a42cf8409009251a43d783e9095e51ac3f987b30b9a1b4c26b8e96a8d7231416b8e62a8d300a42cf840900920f0c3e187f1115e01ac46285cd059a0d4c369835d1c99518ea3194671d0211046c8546787820f14a32c5fb0126092aa31c44b087e5186a3080931ae951861e083c5049617ec6ba545f8abe087a1b6c36d0b9951762f787eca8b70f0c46b530d8ad210da414d30d1051179e41285e6a6bb160c9ae88c491f31e8c28388f8a3ff47fc0fb54598a8202d40d5545790ba1ec24e9c9d306962752710d2651c4151561e183c50b760174112545387860f1492f542980660ba40a89428a8a3176c381544f8ad2004c112544d8ca611b2a25c69f09b5512622c91d487c7167c1f1468d8fee22b434654478cda1a92a22c3c10786510e08086790595510666b834d191150fe2ca8206a87b09141218deb8ac2002c1034bf7981e0d245fb4d519aa2112c6f5543b86021d52a1cc74106ce2e42a1bc66f058950d61c48c56a867099c8dc543186ce17bc8ab542f86ce0aba3e5c7cb0fe950b61e1942b8df20d72a0dd41b03f1221e443813a95cb2b6c56c838b15c950a608d91df1189509e204859f284b01241f454238236477c0fc5421880a167c92b541f8b5e0ffaa0ec1fb28371a4445687f6a8330f041e182c50586158ca0bc00d04115016a02835aa82b197c3485413910e12d2a08c3c501be503e329829ca81b19b493b540ba36a4fa2a04ca3b06922d62a03c3c306b150163bc83c30f0e0d643825403807650062ca8208a7ff0f0c1e293fd80a208729fdc61b0c854fe64128840a65b1e840eb932c8ce719dc339474b8e261d2a0c4c09d039606229b2c0b526c94ea60ec80af275215429fbc0290b1a0bac9fac06b23fe07e29f9c1d527e305543ee88990aa14fbe0ba872d09f94e8e3ca93a2816f02dc05c8022a62b4c541e753ed8d9e0cfa9f5c1d926f94fa60ec855082771afc09d8322a7cf04dc35984b2a7cb1fec3f553e394a6182452753e18b1e0f723f3c3970fcd4f6e9e68022905720ac450523f952a008c159833a985b4f6c91f8c2ca7bf0d3409a93dd8d6a0c8a9edd23f0c1e341a9ecc5c717a9060e0c081831e9d4f5e304874ca7ab051426753d38e224b6a9e8c6b30dbd4f3e0b28192a2e329ec220844b22e14f3607f80fb038d45b68b684411fc14f2e20d85e4a793147c2908519162d4f1e3cd934583aa4d12928c7110a1e49429e2c1d3073a1e5c1a783caa7870f040b481c6a78305a41c0535f85fe4d7a9dfc2cd274e468a13bd23104ed4c2e0ed930aa77b1c6c99353bb82d242329dcc66f0d55179e42083ce8bcb17942af85e6a42302740e59211276f46d4069537582d24dd29dac23307014ece0ec933d01a94a1629d8137250a15429d8c04704294ebe0338156a75b068c1b753ab839e48429d4c45510e6226a9d3c0f505854e960a284cca7474bac9588748a74302bc0568c40a5b71e5496d539f87aa0f4c27d539d8f9a03523f3c15b0e261f9c0c453178c124c5a9cdc0470b42498a1b6c7b30fdd057e0af836ca73317343d98850a72f1cac11d8380a72b451c255901ea5074a0c0375393a5624baa9c8c0b5044e4d8a9c7c17506fd4e362b085710d554e2e2ca8204a71321a4102800b0ac2091a9bcc23926f14e1e4428898a6ab4d5422a53858b221aaa9c1c88d112d4e061e6818926ff1f94424537d815e034a9a0d34107b94dee44088950aa14de615d8022a6ef164c2f15375846649729a6c15b26994dce0b2816700454d361cb934ca6e319b49334871911a21c29b7c16924b94d8630d80ad112a226c91791b3117e49349b080d28f7f058438d87bea6db1dcc3bd8756a6d71c8c3ab536981ee04aa364c6c90f194d9e21093658c3e1152339c6730f194d8e30f8276a6c30964321535f807a46e29aec5cd26b71ecc3f953598bf2092a9abc72b07014c861d19320a6ab1f3406953538f060a2a9a8c79525d54d3e1d19332a69b1c4c1b7534b8f2e0f343a58843917a210a9a4c06701a94d1e97c8642a68b15449728156a6571e849955343834a4cb29a0c7fb10b14cfe03380d7267b46d42a8533b8e3610842715339846e17f299bca950679) (q (ReplayFast.packedGroup 6 0x35a46a5812d036606ec6ae8d45032600dc2c782d701d607ec3f887f90fee1fd43fd87d91172083c1868d91102e20146858087087e3482136cd21042310fc6c8420f81ce022456b831b1ac609b41088367041e355a108c3c116ad083e04481e307820f141528389186a084410787eb0f5a17a403d824a84db0f0c4498d97285635fa075c25d1b21021e41c834101ce02241db83670bde0eb415782a9045a08bc39e87370cc20c74137826d010e22a428b81ab039203aa1d6c0e701120edc1b385ef045a08bc15783af07660aa4308826f04da021c33086630f4205ec18e924082c7001415740eb86ce20e41d681d30f2e0f3c42488410356229407580870e22058a28bc2cd0782145c08a4db187162f9a6d5c6f90d5532b66568caf0a162bda45dc8ad1175208615788210fd5368e430883a9b431e746c2c6df1af3238442583ce95af0f041e18c43188a0e2456b48df883201da096c12d11be352a6a8c40f0bb9237ea0c8da11b2235bc69c88df288a35143bc87810eaa0b346bc80e90cba12ac01a81b3037635a40c98d51119e234c43b87d9091647a426e81810a6a36126d0cd6f1b2d34460a88d109adf0f041e1866f06020b1269cc3c107860bfc9d34d1188164a3a46fc58b025a365c2c383c1078619bc16283011bad04b62c7812c8a2f0e8c5c0412d9a7235140968d11006e0ba40fc87f7115a51141e18d8b1af2128c6bf85171b2e197494e86908a2f0f0c37a88d6825b00dc69c8d11288a342c6bc8d451ac604b428b8d96825b0bd4096451787820f0c33782fd058904b60fc865d094a03a404481e3076e1fc43fc87f710ee1f644568489091647a408d86910d261acc09b87110a2e05740e487910dc204b446f8047107e06ac3d6808509c53546252865d23ed34e66888d389a830d245a24d3987860f049d382cd006e34e446a87fb03f134e601b83c307824e9c166946b0ac6195c2b591b1288a362c6bc8d9709421a440fc86d30ff2215c1ee84030bc53446a2283c1078600dc68891b128d64e9c32b82cd05f623143fb88ad1af2365c6b184a10db21a42688cd45006e02242d094451a7223143f887f910ae350425588e907ba100c20288770112078c6bc8d111ade03a432e80530fda122424584af084a0fec22c8d749a8300dc46287f910ae51141e083c31af2365c251866f11d20f741658d110806003400a91ee9a7300dc04485a107820f0c1e282cd05ea0b0c16280190cae15c4337824b1c1234e40fb82531d5934e604481e30fe21fb42f78eac9a5b0f1414e4d2980d249842e54d21a8c2355a68fc59f0b95345e1e18360997319b493240899aa2514c0444c8399060d3465c48b18ae2092a240c6f50bb90a8e91b83dc845300ac1ee923700d102266a88d1f045238a469c946f27fe51540f583c3078a087410f92d71a5a010400980150abe15a42b585990112348c6908d29247a375468b8d41006a22c2044c3c1078a0f0c10f8569043a004c12585990ad600540208d2d03d64b5c1148e29049a34e4a3793ff28aa34a40158089090222c4151855b0cca368c71d8df51c8238dc1b38da110c620348ab8d629b470f041e283c3043e15a410e8013049616642b58015008251546ea8e7b1c1239a474983671b42218c40691571b2d36861f484af24c90a8e0f383c1078a0f0c10f8569043a004c12581eb25ae0b342cc804128aa0a8c1ee884f0f5e205c3f68da11baa36fc7048e6901ce50ba6d0c3c1078a092c71d8df507ce17c422784371c7d0a8e0f383c1078a0f0c10f8569043a004c12585990ad600540209455054638ec6fa8da70952128c7248e4124ca126427284af1c7e0fa42f888610fd10a8e0f383c1078a0f0c10f8569043a004c12585990ad600546ea8dbf1c1239a425484a306ce3a9474982a30932139474348b1849a12040f383c1078a092c16683c30cbe22c41b086d325aa12ac25384a11b5636dc6d9849909ca36c46d08367054522c633e83108903079c1e083c504960b34182923b1c7637d47278e370cbe0d9c1518e3f086e10e422788b110c61ebc410884f055e0f7407684a71c82139472442a38be24aa49274089805651549ff8d391a520f041e283c3043e15a410e8013049616642b5855f002a0104696822928de38647068df3247a37540f28da31c6612ac1ee884f0f5e0f9c1f4844f095e10dc70f85f101121fb43d684811c4108a669c946f27fe51540f5877907861e1c1e28341043a087c96b8d2d0082004c2b4859904523864690802b1d1a46640a888d71cfe368a114c3c1078a092c69483c3289e00aca3994710056079c1a083c10ef20f0c3c383c502a20d341a488d724ae2d145c08705115e0a8c18587ad04523682a39c34107821de41e1878716da2dbc46b8a3d0e0a1a7c0a8830b16fe0e2c6d5547180d61f2445a929d24ad517e015885910a21f243d9806b069a495aa27cd111d3f112c69d4e8d87864a7273fd23b0e092fd61a6835517e938a61e183c51c5134a6202840b1a5139ce2ca830b237138a6a2f83c3078a0874700c009040d34e6753946f289e38040f294551ce64ffc69c840700920f0c1e285ef043a087c69680130ad21664714843f1cfe10dc21c844f07ce21743f78665088e3a342728e9ea89f099c1e083c3078a0914a278242a8df16042c38ea69bab07ac1e183c5060e4b5a68fcd1f0b02) (ReplayFast.packedGroup 6 0x170e2a985c29a63167c2d0949f0296154c2df8cad22ae492ca178e07006e105473e84a10b8734c42a985570b86506a6f3ccad2495367e6f18d1d80a236ca636d3ff0829052e2cf85a10296527a0a7ce1d24f637720a5c5a10b3e377c2a98d1d28f2052c695814f082a03a42518d10882b15142a38de724f639ba0a7c5bf295a455a0a5cd1d28f216842cf8ddf0aa6155c3bb85450f0a16fc20a8e6f295a367c01a84a3029639f438286d909b2100c96a414b9a3a51e42cf84151cde52b46cf84a3006a16846ef85530a8a052c3fc885729260f720a5d4790b3e105473784a3006a03a4687859d0aa6155c2ac85392952100c1ee928f109e21640a7814b10ee1f6c2458489023a12d40ae88890fc202c4636830103f2492a636c54718d949162ca8301261134762d0859f1bbe52b46cf8d1d1bc6070c3c2833b0b3249ac2d0859f1bbe52b46cf8d2b02a234743bb87850b7e49bc3828a470b3e4ffc2518e6e9a3b16842a985990a8a150c2a3927b07f2491420a8ddd1a3a100c00a80e702a24a3c25184951bcd34ae2a285471a5649ec68e54ad8b42167c2df810528ff37646b954778eee15143c2870509ad378672a85450a8e49ec6f04ddf8a8a151c71e927b1bbd35ce2a285471ae551768df87c2a53b00dc698524b8a8a151ca564e078df249ba684c5450a8e4a72637cc6f05a20b8c70a4c6f9c720b5c70744258f92218a211c5430a8e10942118c6e995b32b46ec8d4928fe381c3bb878524761c146844e7383b2492a684d26f1b05340e0f2857d28b932b63bf87770eae37646568d891b2a1d146b64cada2ae37646c487770f0a00f46568e7304061c146c781b5037a150c6cd8d67032e1b646848d030a162c82656c03d0efe06d40de854304ce36241c08d5b032e35b465683671ac24d7e07a82ff0592158c10451579bb23522742c0ed0cca20826ecc44b1bb1381e2ca923c9bb347b46c78dbd1bb2381c2bf935e9c0f363c7428dbd23da3764a178e9128fa381ca3b8def0a86151c21985e90ac200c48ab884f07ba12849afd23b1d61455e0f291570fda0934332935f1c6147b67428d8f296e112c6de8def23da50bc7484def8a8a151c2d0859f1bdd47b68f6947d296a160c0f085430a8e455c2f48432a3db51f4a5a802f0b0647b28abc8050fda455c332865d06ca38c4a478eb0a8ef100ca3b8e79081234fca4a8e9a94ff011c53f54b79d0a51f42258e06a96b097c1288e068b93172442854b382f214c2a58c0df007249c40954e85889611047425433a8660e026f7ce7924f637baa57c1c30f0a0bfc19d88d6a8bf102ca2f549985e252620fbc58303ed52b62d0859f2957370c93d8dcea7ab076c3d183cf242e4af2241c7ad09061fb26d7c1b5037a150c9ea4d9f8a8a151c2d0859f1b3e49ec6d754a98a8a1352a53ce9d0db2391a6f2c5450a8e16842cf8de524f639b2a52c41925e110562a2854708294ece05793b2a9471b4c20c84d8a94309f410e42299a6a012420285810a8e11bc0658228a93f15142a38de924f639c2a4ec05100e939f62a285471be249ec73e549b81ea0b22a4cc2df1c29525e3cf94910a9552562a2841909a9524e20184d4a9234bcc32145c98f661722a47c66f01ea0c0c164548d8b1e07d2a45c8db114d52265cb834916e90f9e02585a907cd521e32e947323d11ed643d87b4a90b4a8437047d3910a1f4aa41d2e725d552060299244a8ff1dfc3bb85430eaa14ba3dbc7b710a951f62a1854728f7024c2fd843a816719bc16440b1816202cc3d654798a8a150c98e54778a8a150c2a383f907f615a4009843aa8eb046ca39d2cb0d2551c633786aca6c702d49b1546f807a39ca20ac415253951ae0e78eaba8c24baa13bc0b50c3e09da6c7cd8f08963aaa980d301079d51869798644a8ab1e841e45301a602211a421c8430e91513e028803923f551161928358a85f15142a193b8824b03d4092542d8da649baa15c4ab0946366c6be93ff8cda49a29eac1930a614ee607b8494a74f151496a93818da6135a9a1c6f909ad0c7632f80e707ba213c42c8855102e1f6c18e531d87aa48e2954c2f503f135ce6b9927b1aa94a7602983faa4931e543a652378a5602740e5879307464d0c9c04b0f962e142458751f78e5a05d41c051ef80ba4c722a6c53b0a361a142a68ea5a5421b7a749c7a90e151c363d3870c9d1b49241574e7f8096084a734c7010bc5393e1288ef89c6f096c71b4e4985e2096c0fd4e4185e605f48f44e3b8e4213e271bc2ef02fa47840fd4e3384fa091c2b492269c5317ec21c4e2184fa489a6ebc5310a6e1c846eb87549c3f14bc0b585369c3314bc29b8e0982d614026fac6550f1a37ce26d86c509a9375e3d284da9bab168402382129b7f167c204804907cd36de20491589b670c941114d458e461d52685c5a12761337e2cf84090b9903ae07581f691731ffc3d848398c0e337a3fac77b0ee61fae35187548e7b1b449ea46618ac2157c22c83fd0a2f004c21b43b7847205c41bd43af81da0b5c157826f03f509b618193b8800b357400282d71ad100160028d6881d71ffc3f9400581d600dc2c781fb0fe2201440b826d01120d9c002831b1ac60c24a168d7e875b19b4154c4e524ed001615582a90ab60014117431d915a0abc44983970d250a962c6865f03f20ab4137c8170fe1083e0e69380810f)))) (q (q (ReplayFast.packedGroup 6 0x21643ed87fb0af237346a784b185ca12c2151c02b021210142c0814f054634da443c109080a16042df8d151a3637640168579029e4d022e1ce070b851f4e2ca87c9860e08122acc0e9006a1f246a78dcd0ab212c23e4c81700da099c3e48e151cce37ec3328d028f9303a401a86bf0cca0b64157811d06ce05f46ad46bf9ac2112c71845c38846042420285810efe06f42df8d671bb200b40a780e907ba21643ed85c31b96165471c817d023a0b3416c8209040a383c006863b8cde0b242f8c2670701170e2df8d671bb200b42c0814f084603a471b8e38896305f408e4423821210142c093ff096216fc6be8dd9005a053c1ee884f10b220143fd85c31c8616fc6ec858127fe108c6e88e5b05de096c0fa44238b2a0c1c102824d0846099c7118e911cb650c46ff45c38b7e37640168109080a16040a783dd10b21fec3e487db005a34dc69985791ba2500c92282cd1cb6388c0be92088af30ba40fc42a58b2a0a922acc5591b8e0bbc70a455985ba0b646e644238efe06f43378325058e0b1400a84228a730bbc1748e38896316fc2588dd91aa9137e34f8b5e8963053c08484050b7e12c42c083dd10a21ecc6f4926f0da65082258c035006e32b46e14423843a09f41c0414f8962108c0a782ef27fe128c72d414f884612c408484df27fe00cc2c1854509463a2c9a1814e89bf108c9ff84b10b0604242a284a31d16528c6e244238962160c0f881e1020a01b42a285430a8e12ac9438df107aa48e424a92691c6a038c00c80150ad6195c2b882dd08763a2421182ad0632088a211c81d0aba0c5421144b18b7e12c426f84ab1bb5137e08285450a86137c25592871be23a7424a9269001a00542b585631cde082226fc4ab28ee3a72258c4a327fe12c20a7ce43029e34ca258ce91089650aa244c17d155910562ca83071b55053e93781510da646620a5c7550a6504ee1798c6c821316fc09d814b195a170ca4f81091a5623a442887b30a8a053c26b42a5860e08220a7c1091a56102c03686d324ad052e2a28547295504ee2df947f0b8614e4a4f81091a5600a42c184df03f21fc43fb881710ee22b4a1494230ab2377c0a4814b029e04ec20a84b109120a949ff8e7c896315145dd4489910e12c209dc665055a122409d86bf2825052e19285791c0e39f40a5942d0d2114e607480e70a72105433c814e8ab3378c1e881091a5600a42c181f90fee22b43fc88570a8a50a46ef83dd0806136436986f91cfa052c34844df85de3782084c4df1caa137c2ac8dcf021235ca2acc4df1bc6053606f9278821304240a6856b0b7e160c8f68539006638dc9ff84a3082914e62a2854301c603a424d8414821305342b68e7d0296042426fc4111a11052e2a285430cba197c20a9239029d04262df947f09be373c73e857f0eee1e142df810500660bd40848ddf0e0a1b645b481f906261fdca3c88ad02961052084cde300a239f426f8dcf0212205c17a8e1d043a15fc0a6856900da09f46fe81e10a86151c3f685f1086639b2084c57f0fe2042401992a889bf378c0288e7d0afe05342af806d0b7e32b401d9309059a14e46ef82f9029e197c0738e55006a12ac2ac884f09be0f722acc1e7102e1fb415783671bfa51f473685ed1cf114e616685bf195a041473e857f06821b641889479082a19742528691119e14e4a3e8e6d1cf211146b9453980da37f46818e7889bf100c03a414da90235cc2258e78829712943484117860e500a084c5bf28fd01b62df85990b42167c0a5806d1a5652040848cad2496053408b814e829b16642d0859f00da34aca408109029a49ac6ef414da902367a084c5a10b3e01b4695814b059a16646f1814d24964c24a0185631cfa0bb41708ddf0212053a0a6c2dd05d2053c68e8dde822f0b5c72a41099bc6021619282c7002a36ca036c14b0b3e16842df87d31cfa01b4656924b05e23782036c59f0b421f4c73e840b0056052c686859d0aa6155c29c84ab05c20f74427885910ee1f6c3e4814f28f2105404280e90912045c245815d00d902162d0859f0fa639f40a582e1029e51e420a840b0056154c25583dd109e21dc2ab8109091605342cf85a10fa639f40a582f3095604240428d0d029214e42ce8557081600ac2a983dd109e21dc170814f28f2105424484b511121f8444288510f66166c26f88a70dae37bc31d85d0829f15142a3814e810b102c015855307ba213c2ac80430f5a020c0428de528fa37ea3e9c59f0b42527c7038a9c80db01b403581cb008a010c3e984b4953b167c2d0814b038615143c285470b7e377c6f38e7d153a32b48ab924b05a249ac93d833d2362377254ec59f0b42377c0a8859f0b42379c73e949f081600ac68685530ab2150c2a393ff24de105436984a301d20f745508a9d153e213c42c885101621f6c3e487b3022e01ac2e8815d0a1601143cf91e2a4d7052c2cf85bf195a492c1718e549bcf052c2df82eb05da379a737c2231a630d5c26b4c6d83021d0ca43414b8b3e1684698814b0b8712ac2518c6d1cf9052e0a5859f0b42527c2e18e7d0df239ba70ec319064a387407382ac9cdf49bca4f45c39a6200d42cf85a10b3215142a385c3249639bc201840b07f234ac6f1803b293939be69880350b3e1684a4f85530aae4e9a687c03507ba213c40b80e7055a4f7c9474d0d8a8a151c687927b1a19) (ReplayFast.packedGroup 6 0x44d2a8bc3a9158d545633c833eaa270c1c3aa496992d21cf25fbc3d507a2131a5facbf517ed25a60f783d50cf215ea4b3c96712d215eaa88c2b506754b9e0ea810f25ce4a7a9f8c05b067d4f4609b855927a212949f8550f8e360584270507f880e41faa86c88111b21b82a85cc8b0999542681e844b1e9d541e0b58498aa0b1e54a82474987161c4c34287489d4b1e6c34485191d4921360ed839b1099541628f85488d0f1a243438bc2a9b71334a6d84c6aa07022c1235501a4ca1402a7fc1d50a3212aca7448719cf221c473e54fd8a0206dc26754fb82222ada569c111021e2b4aa7cc11129ef075409a94e8a9eb1a1c3428b5ea7274e4c3a5542386aa508aa68c0a329a153ce1ce93f4a68b04dc3ca9344a9e353c41aa835114a953c652d835317cd53be1d18ace9d4b3a942a454ed8a3e075463c474d8f221a143a6418b81460e94086852103154c7e296931ea9d71e6c2a854e9a5ce152aa73c2b123e149260a2833e98f34e4c9244ae398f2539c5714c79821a043c63c54e782222c4a212c049284e109403454e58f2a146c97554e385620c52a70c4790965324e1aa83491925537e0ee8d66a9bb148c1d193f4a9b704fc24c41958032059c0ca54d9826a4d1297fc2b12119378609a8de08f631f143d844ff839e0e4c97f44f989fe13e40b79264a55b0e649eb484d8a424ab442648298f3620a2a6bc6b3096920a60ea8828a9ab1e7c2a854d38f3e15227e6c1d5093d18f62e3863c905320a49ef4f2d9f9a3cb2a68c10d0315533e0798146a99b0dcc0e354cb8d6a0d34370463d8f3e18f42a8474d8a4a1d32a64c7a32689531e07e81c6a98b0d3c1a48be2a24f445c7d4843f1f3d1d163a28741224d0fae2d483eaa98705d40b6849881d703ac73f5161828a0cf279ccf39080e4582067d1b5019d39fe2d48e7ea98345d42208feaa1573dd422090aaa97f46342258fdea97b4f3424c54878e02521aa5dcf2f080e45620cec7010bc9062e0c5819d03191fae3be87750fd5061e0d18186a97301641114b7b949e2e7c1a48b7aa96f44a42058f0ca96b481c19f54ad9ed61104844537b8f364deaa55c4790ab1528e0ba8382a10f421c844843d212950c602e9226a8531be41b151a580b250c23fec5a11baa1ff42e54f3b8f3a074ca144cc999924f5c67c4f2da34a3cb2791cf23080a3ceaa4fc05b097e0ffaa4ec1d50d6a04d43cd855111321f7441388db1bc2055417086dea927182c0518f54a917135424c84ce80eb002c0098074a4831ad409a9240a90f1be42cb548580a2013c19f54818f3651fe0ea8550a8bb0d3c5955067a0ce3b8aa2cc80310c24812a18c32b044550b62228454a7af076c9eb50839dda101c841542b9dce101c83e5429a7be4fe41e55067880e419a52bc34b14ad508e0e993d6a843181c5f9541b82220552a09c0f5058d4fd695e921710994f5e3d1930f10994f4e9308068a74f1b648c853a58d0e44aa9bdd4850aa14d9e37c84daa10f10fc2239086a6ab106c03b534182d20dfa99fd48b0dc118f644d88bf0c790a26144863498074cfc1ce838518054cfe5fc839118214cee5958b3d07162ca2990c43f1f5d4c6e225843f1ec54b5e2208fb8a5ab45dc2208feea55300ac20580471baa5174034528583ba064a93fcb390c1e2f72935cba3072a2e02925c65f01ce0aba91ccba307562aca2bcc0e70af1482659e8aa907462caa8f6d22723c7004c1234db38ac6157c1928db3002a0b2a8ccc4a5290d0ebe33283ae9a231604688515783aa4a12444c1d1267d0afe2ba82be800b04b4002449f8a0a222209dc49f027515363c8854ca26714249e9500d85d24fd2748c79327ad2df61e28b7c9a1b076468642a38b020a8a386c3c10e1939060168e40877f0efca2c4e7d816a4d9a73cc161267539be0ec927e9cdb07a496b4d9f860a367a71bc39f263507de01481f69c63073499048f18e5623c2463c1e1118d21363d1884c9c4300ec8e34e1d820a32b2543c543150d37fe27284389bfb141495e4df7807204aa6f8c03703f137be36893a49bcf16ac2d6878c9bcb19bc17e86aa9bc716c47104de18d6a0c826efc23323ed37760b584fc9b8b016c1fd4dc38be610ea02bc057038d114e05784529b5736ac80682d71ff136ae17782d920c1065609581949b3f48ec91e859326a935ce33982c89acf151c05e81c69ac3074c0aa4d5b83d60f442dd92289aab111c21f9132951f35546ad8c5d021a2a3a6adc113021e29ba6aaca2d15b6044457e4d37870a0e245704d2b8bf6024c29684389a3b18ac2bd4d0d815a4edc9614d098c121e4c3214c6d815e186422b4b0f8cde1a92239c63708e52a7e04884ed08711d4e3ba877d0ea52a763d28702911323cc9c1854a910f0d2c1a48aa48d4f1e6c9e845c39d1251f470545798cbe0ab22acc79b03aa4dec9f342a3880a4b7a0a7c5bf029e0a8c6ec8d8284530b8c72f414f829e04242028581006a0f7442887b3045201b42e542298c6e08a42a380df08e108a6151810907be16fc20e814f054608a408444b18cde1a9a211cb0f16210a8e2e18423021210142c085bf0af207c46568595029e00d407482a307ba213c42c87db0962491401d8559040d12c669384b11a2915e62e18423021216042df85791bb252546a78d6d1b2a221c01b82e31bed15e608484050b02053c01a80e907ba)) (q (ReplayFast.packedGroup 6 0x427620182cd213a103caeb509d88064272adbd06f1f52094485e4f299e5256a428183412a27577c3058b9f27aa2f52794c77d0eea3ca4994c5ab24461d52794d09b2b7e3ca420182cd019656da84ed3290b1e56ec128909ca1371df43ba95129e53103420b84031e520d04ad4850321360a5a828c25904c2414284dc28104d60b3406595df0c1a182c76f95bf2136571413095e09e53103420b95a90682100c14b828104d6140c16680cb2b7e577c72793290b1e3ca2994d0972552413276fcedf2b794156994905504b23d9276fc25904be3b7aaf7d0cb1fc2094484855eda12e375482655eb8b66117c31a55e983aa53a2af3cb9d15760e7c59b55e591964c62af1c40b1d75458e5ed8b9f06aa293a764cb2b27ae2cda75fcebf080a3b22604c40b080e458a5ffcc0927aa3092465c8cb2b2d2b366048acd07122ffa97ac79f25ea18faaf0cf6925523d62aefcb2b27aa2cdaaeec3612bb7051426b55d9894e4892aebc58f21374804adc8f710092094484d5015a036128480a55d581d2128c9475297a52e253c0ed893eab0710742339582aba70c5c1928314aba3128491255cf8f0607ac2da92552a62087aae6c5870b02425aae5c5b5244d56be2d0935ca23b00ac9124f29ab5e480276ec4ab09464472769cf291da6128476e4f298956128c7945299956e4a645cb55c98cba1a4a846c1752119571e5c6838915793aae3f5869b2545083e1c4820e99cf1e7c7554cb7996e4f5467355c597aa4abc5cf55c397264f5c5d555c18d3e2a729edcc8b27b556fe1428296ab7b3adc1298eb49dd709448674e4f9d96393c775509da0b256e484e55bb9ed63dd4adcc04724014ca61299328ab6f463485790911e5e011c2c19200ab6b1dd43c1958cab673fe40a8906aa40300a490081f8ab634644250917c9ee301240238f70ab5f012402390a6ab5b00d42559224941f19e45074e8583ca0d9c742499b9336265c4bf95ab86964f52a94c6a30b2d2b265648af9180a0e4c64a4a33946654a2ad3c77d0eea1d543f595a697eb2fd452d55a98efa1dd43ab55a78d363472a96c4672a5956963cf9460ab472254ad0d22f26c52b26564839f07122fea564cac9070e2bb2107c15b041d2ba6298875694af2fd452b8a62945728ac57453478f3e4d1aacfc1d306aa5662a94d5612a5143067dc90c104a241e2aced3cd092928ae1aa8a2aa68f182c9a3559ba9aa171ca304b2183b6074c54d4887910e2c841aa8a82a063128481855998f420f3aacbc7a10c855656a6992f3a5e61902987d30f24293f0e2038fc2ab271e7c9a355918eea1e0cac7c69f0e09563634f87069b0b1e7436986b5110e3612ac5c3d1083928ceab081d3039a28ca9a6c23327812ba65748349146932c6226886d112d32463be87750eaa1fac34d9254906b4eac41a934c9643221c6484af596420e2c1d18af496432c841c48cb0ab1317cc22d8432aabb1e2c3c485f50496557404581c6a457076491551718d0a146c9d14a7b94f611248b8522b813a14849155587a40e1cf2025c04b0429191e2948646a4171e4490555858c0e1d2aac1c5b30c69560634d8314aaff0e3c1c88b02aaeb1e74aba4c3f815e02b461f418d821a0632468c50d11a155f628c84acaaf7076c2a85541917a1d1a426c7a31099033e06792ea92d31df4aaa87eb254518ae31583ed12d1283e0808498941b101c78749db856255041bf43eb80960faa4e9c9db13a60d541a68a0c93b728644ed8349141d55e61fb805ea2b7101c8ad51ffa3fe01aa33dc2b50cf555de0908192a9fb1df43c194fc84f702d413d4a2b945a0d2c51555758f223352ab9c38f19294e4e2919392aae30ac41db556f8d360ad4187556d84720252ab5d12908963e9aaaec08f2ab918f6303863c87971e741e5556987162bb2ab3c5b30801559633782c6aac71e6c3ce8cd0aa1b54349f340b98172017aa20ca8506962a4a649cc93288107ce014920103e542960248047214955860ed81cf03aa28b2aafd14308163c52aaec5f50495556e00c82c8aab316cc1fc55578172050402f55518abe554286dc2d921b5434e885901305c2434aaaac69b2511542e5fb950aaaa70e141cd839d15ed54a654881c915fd3f9e7f385b3083906361cd952926fe0632aa8c5610c694f6e3c587890f06017c26783d527b554b62b6952caa9f17cc21b515d880e4572408c66f102155362fa8246aa97023c0e35549a5e6534aaa3c4a311d15516519811314ed550e158908d2a8306dc19d553f88163b123a6c60f0e9954f600983fcaa7717d41225539821e2d7a9a0c2b92681061e28e8186aa6f07bc19f5535a6de2ca2a41c795290554ce2d585e0aa5307341cd83caa9e7146ca79551d8ad615c431a48d18a8239e438d951c82ab043c0e983a30a52234442288490fba1f940aa538f869e2da2562c2b9271d2b0e5628ac307122f92901c78b0efa1e243c192a3240607b40f79528958b0e6c1c28ac4aa630cec19c8141244d54a6a94833eaa5f1034267552d8ae618d2a95c1e71d09520e0ea81110a36520aa94c1b70705549e0ea854caa4b05a4a91c2b106fd54860f581ef0671061e0e492eb1132225c3ee87e302ab061c0aa551f8efa1dd43aa551d911a22aaa8dc5ab0bbd5466014920103ed34763178d1ca5cb1e4434286de82a74b940a95515828a545439e52d7a5ae) (q (ReplayFast.packedGroup 6 0x40f4251917c855b074c0eb89d8842b168418d85cd115e46fc40b821500060ab2b31c03d238d59860f2807f0f59597e37a84da9d47194c2384d899b12112c751565d81be0a6263cc79518f143ce07484a509171974245500ba1e64044250900aa1e712ac25190f2acb705bc08156598b0607dc9ad8cdea42f35e490b959891e714146fe938311e5595e36284c6acab07740cb564b8b5e0fe20b9c1732c95594e3d487a70d4959460868c76a5cb236c972564d82ea4cc424b964cac9f05d4b26c72d06fd487e2518e8e831b0d3c0c64ce18d8a134490f483990723382b25c16f00455926add878cac8f06fc267533182ea4cc2b22c7250e5215eab21c35517354bb62c592eca393002c8e45641851a50c2b1fc2ff23a138965078e24ac7b1ea43628702ac77005409352ed89420f7497684858a7a14fc32e848487c7150429f83e2ac7316642f044878a7a14fc0748486ac6f1994156545f8b42011c427945f237e4ec29c3c6190a3a51aa25ad4d5270e12d2b1ac7410b0a1842477c0b511dd01ce01d805100e558ce34b869d1a3958be1e186c70f1938a60498e28a33f0174b1745d78bae174c2bd507f8d8a1c12112d19f04493ba6774840b20fd58c64f38067147558be2dd83fc9dd33ba42028ee4a83b1634a0e562d8cea19c43c6562b8cd619a43c656298b2a1ab2b13c7110a1e1d1ab12c1210246030a977c1d7070e0f32723c0b525dd39167238e45038d4c3e3d1930eac471e8498756218d861b042bd53af879e06a442287dd275d4c560eb9314ac3f44642509122ac3b176c7495315a62a0352a6bc1370d661e741e788450fba221446d8d6127ce129436f52f9826e535a90ed2f924394ebe0e893ae8fbf1f7cacc56158baa5852b0dc7210e3a1dec2688a9d0d3a536c1f89228ac3300f44344d798f3e4fa2353c79b06a235e43535617885a118ab0ac5d92451584e3cc93e91132226c46d88bf0dba58463b48644ac1f0d5490a560d8a324f52b05c69715395826261805b07fd581e36284ccac0b162c449865f28e557beaf78ba6ac070fe4aac96018b6e1e32343c6872c01456e2af8208a227456c7984a0d941a444ab00cb6917821a2c5ef55ff83d60a2aafed25905154d4e9a9833ea3bf0e441ce8c98a277075c1e648ef8c3e4d9447782789e274c540694115a276102c7894033806607e48ef8114abf719b424955f98ad61772afbc6192bc957ce30c81189b632f946d88bf2abdf2f042e38bbeabd706c40dc92852aee048c05b55cf8bee10caacdc7992b3552d60a28def23ca50c4a5a55cd8f3a4c3e0ed930eab77175c2e99228ab4f4d8c9b288ef90ea205213bc2772615047e0a78d8e82331e8447783c88003047c0008118a8d71e7ca3544818b561202ad2c38b1561564670f92850a6d562e22d91d4ab072acc5d18397170155d63cf879519b1067e282819ea4db08e493642898bea0a22ab1c58f2b9955563cd957490230c04408552d8f32558a092c2ff0249545638e9554aa231b2ca884de1869a3782a74c6d12a292b163968ac4a66b187c99a5491805223129a0c72726814c7e390931ea2c31b448b054318b7650c2410c1e710413f9eac58fe6a87718cc3138296a7b7051426a50c1ab4a535284bc50327a9413e12f904e82a707540a950519eb643027afc9bb137e11e44d94f5b9eb63d7a7bdc5f308653bae84b8eeb1fd53d6e130825704ba3d6a7afd0511ebe094c7bd505184be4142994c5ab0c694a6693b852d239544360ab87df078d1e2606f8788a137162c01a84ab25a61a523c4c64d0f11415682a95ee9e530d2c5ba4d858f3e5244a694b21996a2c8446547eb8b6a087a3c4cf290fd607fc3c495330efa1dd43c1909b2b2236143aa943b0d3647cc46b88e52b9e0ce26c2c7890efa1dd4a2587548f172d149b28b948f133ca43f581ff03d21df43ba878321361d54a1d869b0d3e56ec3c4958b1922573c19c88d72b0617cc89347898eea3ca43be87570a061fac3aa830b0d3e1a6c33e943b213607fc0fe81e90f161e243c184d723e2235c206828d2a5a573c13380db01c257cc95593db0be62a7c94581c71466443494c812f26522e745eb8d8516f14ca69ea94e9021e2aca84dd09b0fd544365268a25148228fc1c493d68fd7569c79487eb0efa1dd43aa869f2a360a3413485f526520b34065944b2bd6443479695f597262ebc1aa8a42ab4f3ca413481ed0efa1dd43aa85f50fd60a34a9695a705121a7ca8d93290f064754ac195f389ae4584af8c8d7224d232e4659598a21b447c8358f09213a4432994cf290efa1dd41a093290eae09a428181ed2be2569c23655f1927e4f544a755ed85624aaa994c77d0eea4ca4794877d0eea1fac3aa82690d361a7c17e81ed0bea0a34a9695a70af60a242d9841d0f060d8492484d6ab8f571c5cf42898b6a0a22af0c5ab2bbf164c2f055d7980a4f5460c55b597264f545d555138d3e1d52794cf29052e18cc236509d8b06102402492009e53427479495b52a26458c30595beaa271df43ba95132b8b140c3ab55bf965628dc1aa8b3aa13b42740f492c119220a5aadecf0d213e4aa489455bb8b26546aa1dc77d0eea50ea84ed5bb213956d6ac884172b6956ee1408296a13b0a5c84e892b1252324284ec29704d656fc20180cb1c9e42747b5904d004a011c03487c3237e57b473f840f2101) (ReplayFast.packedGroup 6 0x1acc35a890692270f4c1ea891292eb0f441ea89810e7a269a481c3d107aa240a4b6c3d107aa25b439e8974ae3b0f441ea89490e7a24d24dbc9b70e7a261aaa0d541112d271e3d18797138d5c6e1d192aeae3311b423a9717817a118ab8ac7a10c895c4e30c861b135a5bf44bc4fc99f92112c8b453f9a7f20c82b88c09d1a19233621088ccae1f06f43c6568b84be41d2b1bc3412b1a23926f8c58f1be156363638338aaa70c6cb1b88190ffe012aa1ac16906f54f963bd9288891b14fc29e848ca637001c43584288bdb07842c485ed27ca07ea95dc3d312d545b6aa994349f973f2c8b649199232254a7e5c43f1f9545be8b791c381be16a28b7d2750b513f2e2258fca92e325241f089428b5316a42b2856d07a225c48e18f2ca1430ac419c83370ef65a2a4e4cf7304c242824b8c5a9128125ae7f1844122dd258e3bd87710e0d257e3d2958c9233181c4ae45a987a2107432989530b52253a464c1d1123116a63cf85a92af624fa2d4c79f07a210742df86530b52232444d91b3117e191432086130c3618644af8467051a25c24afc3d107a611c4b7e84631202029c0ec844b01a523264b585750aca15cc2b6895f2dfa24fc4b187a10c321914464889d2af6259a4afc5650ae625ac2ba856d07a6257c30d896714f61e7c28189c88b534aecb7b404b8b52012a95dc24d07a2107400891c70ca624fc28183d32576182c98d89c304ba4aba95dc3d322d940fe95d903f094645fab86d46f03315c2e3bd8754ae13027c06857078c364d1a010c1dd0042004409592d8ae0b141c43855a7844e569ab47c1d901a551860ec93b7a76e4baa4dcc61b292d268eb479010922f0764a4b4913922e4cc4489499187a60f544c893311345241e4c4873d1371240e481873d120d2726a308548938b5c144e2879f13915c163cc879b138541e683190789c770f4c1ea8e3aae071864ac94bf789a21b145fb4faf84ba3ebab80c1d90a965bfe44d91b327d539ce04e8e72adfb18cc1e883d3018e118a8c0d18109464102b7dc3d107a6189c2315179a2f212848c5475badf61d6c84a56fb849e097486656f98e7a13529cfc16b273d2706292850d13815bde1e98a7aadeb0e2c9575057818e415ab79c2b12cd15bc61789060a58f1b1c19c92c72a615bbe33a8492addb176c268963ca417181ca4b482b83aa482c4158de0ad9356fcb6454ada63652b2aa9c3a315c950d6572955328695bae0b084e2a2e30e2c8b85079a04641e417a914ea0c7418c1789010a0c7418c7fe82db1fe1418e16c82f320c513c63c684f12d415ba63508708adcf14d453d556d82e255b23a5c38b0e953a0622584411d015b9629181cf25b55b8e3d296e189aa1c2ab6fc51f0a322f0ab6ecb45266a2e52b6dc34f068a2dbab6cc35901660cfab6bd4dd13b95b561a98b5898f31a2c63c56d385d60b8c8a356d197422e3c1c58bde98f3146c63c54cd86625332b67c30906c55b3636396cb8f4a1c2ab64cb3716562aa4a6e8b3cad8f1a842cb4a8582d61cba53cca8514f20d241a28c62ad6b422c2518ff8827f04fcb5a56c58cda1262b61c7830eea1c2ab60c6970d3a15ea9d3d3a723195afe54b8391151129e653c8343152531261d48ca0950b3124542834f19115af681e84ab23215aee7ea84a11fc55ae612382432d6f17e41bf52d3a5a61a4ab5ac6c509955ace2728534961f2c3c18656b1807601ba117c1450801058e1b38163045d4a762c7929cad5f1e943aa877b15394e0e0ae9382a9d7182c2909496a43b1e7c90e528d83b253aa31fc747118618fa10ac65f05aa0852000d28d00015ab659689e500ce28da924c6d124915aae2728a0ead530c1c18091f0acdb59b493d56a78b2648f2b52c5f709d610e2b51c459233d5a86b168498ad3f023422e8434ad3b15ac2b185dcad3713acae756998ca61792986c00900164c341fe569788b20ff2b4ac65308e95a4e336969189ca1262b47c2df05e20bd48045011a0220b7417790e6a023409416b90108d0f0b3434356498a3a4f52ac3d58723e14e0e0e7850b0a9e4e0c27046498f4a1924b244e978ac215c43564ae595ca554cabf8aea9aff032c14e488f9d2e112c6bf48738ae21262364c5450d91115633982ca8343108438d81611cf2138c44781a110e61152724c827063d13162628400954f163472440d799262a9a068c0d10342035ab08c799108a211c46d88bf2c221b82b46c3bd026a1f82b45c1b706fd4cb6057932ca73b141c21084e298db075c057939d18d9138e975938309c55a268d9889b0a9556163c99584ad0f157c2b586aca5e74bcc961475f83421d7c46054bd818e58b4a5e554b8486022caa5568590d2002c12153ada75a0c8ab41c65f06ce0aaab40c61b2cff1e7ca308d78acfb139c24950158946406276ecedd202959ee2b48571059254c2a7ad4f516d559e6507873cacef0bec1b1563781da58da137c0ed04de58daa6bc1d329ad00160028d4aa99f533c0e34f859ed6093c7c2567583da07a4134567384c23d725faca0f281a0c3a52bca5717e91f2e2c385810b16465a052c02f03f61f2c0525671a232128c80b4cfd8c16183c67e566f8ad215842ef45678ade159c2ef55ff83da57fab36d1e502b159ae6f7943122c1531e1e1813d298e59a6363833aaccf0acc19b5665a6e6064a45cc8b9042545f60798df693b3))))) (q (q (q (ReplayFast.packedGroup 6 0x148404e80ce89f7140427d87210a6d16a62d4839d07362c5a2d4cc7b07462b7a2bac4db1bdd15ce3d093008adb101c2028f188acb133c26a449f83a61f7c6b044258b160f721f0c79f27e500464a7893f00224c3a1eac7a928a10f4678384051e150ebe203840b221d01c60ed802187424c4200bc6c700390046487893f084a00441f085a907a20f54b7c80168023253c008807100420ebc49f834912fe260c4c6838b25c100860ea83af07aa24fc1a4897f130a260c24f92b3130e2a1c490401187c216a420b80210d8e0d0400e893f138e004423583af123224e44a7895d2dbe1d2a2acd07f09aa1c221f0c0df002349d4008407197ee0082008c0110b5100763d2958e8023004401084d1075e0f5449f8939129225144a792b311e6247c4a5939f150e140cb7a895c802f24fc1a48934802324fc00892bf068200841a4829d2e3a23fc4a0892f126a12bc03383db037e5bec4a18971266a1f344484011802e004403883af2dfa24fc1a489432e3a23fc4a083e100ce31b44a9828f003a15cc1e88249258224ac77a8ee504a63c82269cedf1c9d12ce20590c2875f24fc1a483af12690f4e3038d84875f24fc1a78933127e074c010834105625bcc0db86c72a860f541e9933106ca0ebc4a5895d0e22253c28488f7258224ac18783a10cfa4e8a212c34f12650f6e363833c87b3142c9ea43afa57e24e4158963686d7146c9ea41a388f212cc0d192e2814f1ad44884021928a10941b58945014e255c2ba856507a60f5401086a507b214bc998899d0d0a3f4c3a44021928a15942ba83af0d56008405389570842265c4be893f0d12243435386b512d90ebe4a2836b075e0f4c1ea8fc907a612844b243d987a60f548b384a122e50ebe1b583d307aa3f244a2836b07a6128c1d7902d08963d2a1d7c94507b60f641b580a70aca0f4c136830b09a644d48769089075e096c7e844d386d60f4c22584d31f5e3d8a269c44b059a0dac05383d30ab203b433284d3055e41cc40e87f7291915661e98f8e89a7112c4a283db07b20dac05383d3075e3d8a1b5c94506d6109628189031c7623221b5c021128a029c4ab83d307aa0dac26e9331132e1e6c2a4889b236610944c983d70882264423593eb12091096010846507a2029c1ea916f09a61cf44cd893e88431e9c6a2436b8042029c1b58425122a1084489442592ae00841b58559128a10942b68421295625d22b6c3d107aa24244c34559937a10844d6442592ae0d3435a89450f361524a7b889911b612ac36f402192ae251401089c513860f541e980a713324cc42128f5f137e14342ac442580420f5421289bb138627144a283d3014e266499889bf0a1a255c2acc5491132236c1e883d50e7a262c35a891b026a0d34a7f86de884b00844e189570ab2246a010c3d307aa5bdc01085312662029c49c4021adee140c05384250ada5bf40108997134e25bc482844b1a190086480856d2dfa008414e456d884a182c48096f70a06255c3cc85750aca15cc2b68471128623044b385491142212c49f88e5242923061e9931f014e0a3449f88e527aa265c4de897926de1084ad3442587a6240498f8fcb2dee140c4a288c108e211b406580df0806105c2128d850c32250a212c3d107a60f544d689bd084245448b491751e4a0f6c23c84249183255c3cc80a72dfa249c6c28643132e25e4460936f004248bc113924d1215249eb7e861b125d24064a289570aea15941e986a512021a144b24901adee029c1e983d5133a4cc429748c991921494480892692db0f441ea89950e7a25fa486c3511d49241e25091389207146428689bc814f029c4a2474b8e964ac495e474987a645da053c90312ae1494053893f121a241c3c8890d0e922624475834b25c925967e992d4814f0f441ea873d1206255c34285750aca029c35284d7257524461a69526921b1c4c0ed917092131cf426b916e9207029c4ae49018a064e7c4e048d18f361522464c52b0a4e26d2454cd55226a10f48a440a7814e38ec28183d5150e0d9494b47b18f6201aa3b7c1d32b31029e053894a83431e0c26740a7814e253c49f8507257a22544458e7903420dae232836a8343255c4d2819f03410dae26d916e834356ac4ba40a78342255c1e883d506d626a4b7e80a71366270c4df897b121a067c29d8161015a07644dd928d0e7a22844c5968d1235029e1b589a92dfa27141dd895711a214f438d80a7120e26c44bc971312161dbc455850d015a46cc45f888d0c864c9c22288c901a5029e0b0871b0a7a5bf44e283bb12ae0f441e985070a92228444e89031152184c30d846312e62404053819f03b225b4b46891092071acc35a896d0f7e240a468c9af137a25dc48485190c360764686844b292d0dae22784708343269c4d488d10342186430f897a834315044e283bb12ae06844d789bd137e25dc28c94d3112a22749178965115224fc957836b26c526de1a5921492cb0f441ea86b30d6a26da468c93f134e26a44e291c3034226f44df81db268e0a344b241a191a2141c0d048d18776255c48388d11361470e3b28619138626fc0ed8161273926a64ab89a5135a26a40cf850512ea56ac49f49a788ce470a010c9a70f1200828e1c4db23853f5e7eb84a11fd13cce8e78cde9e3f3c7c2028f328d4f076c35349a787a20f4cb8b4981874a5342483c3d107aa) (ReplayFast.packedGroup 6 0x47dc1654aa78b221bdc2584a958c3626b2524c51f255d27c617a90068f271e4c30393fa938f1b1438349c58f3e19124e1c6071195270637b938492b71484b8849478b221ab202bc05b00ad24be2ec85d50af523fe0ba872d2a451ac60ba872d27de125c1bf43d9812617ec123434baa4a0ac44b7892e84f71e9491041cd9732140c2968bc7178a076c0e68bc90a9e2254445894704f62d349ba895b11fe2e2213dcb99178e076c28181cd1792153c450884b113622fc44a83d906821e8c29d852d178a09ec1dc834b0c36258498589f10b7e077496c8b890e360e144528b610d621b5400e8bca92b7251c5cc8bc703b6140c0e68bc90a9e225444583d90a5a2f145dd827b018e4dd43198b8902c21c6c9de84e1083e11dc231828d13e211d4737840d070a40fc5b0869f14920d545e5494797322f1c0ed8503039a2f242a788a1109609ec599930b070e2e240b49285053d07365cc8bc703b61e8c2968bc50a0607344f8846917664bac44a886f1cfa0a445a641cd8f4e0f645cc8bc703b61e8c28192eb1142212c4a38b3325de4c2c5c483990e462d840e695131795251e2818b99178e1e8c0ed92eb112a222c437852d178a251c5d98e791cfa2e249ba8b4c928f11942818b99178e1e8c0ed92eb113646cc5d4828f169a22440338a4887b30f645cc48ff9cf22eca13dcb9904f623fc5e3909714920d041a7835506922d845e58b770f4a1b1c4af89378e0a243620b84d491ff09ec3ac48f98c3224323dfc3552b991e3e2ed88fe87b3425c5e3427b978e4dc45438bc517320f6434f8b611776141413d45e7869e4f521eccbcb17324dc45438bc514920d5447c43cba0f60b8482e434b928e1efc9b0813917110c7e062802284f74af4450884b242a0d3c5244275873e4aba0e6c34106962ddc850831f0e4608340f582b125fe57b4a9288dd036e06f4113827b15722e645a6895b039a2f2c524835504ea2f244b49515137e1c3213ad599246209d213dc27b25fe05d45e28b990e46549455c85b92a860d041ec8bc684f70c7c1198b4d044e083410e821f173209ec13a431f97321c8c18f8ab92a4a0f2c9e0431f863e4bfc1e5925c863f2ccc1cf81cd063e1c8c1068089037a179caf692ab04462ddc1508ccb0f1e1e941e68bcb108a0d2c35a8e488bcf05c418f8e328797528418fcb330e4608345cc89b717961e741e58ab92a4a4eec5bb82a106961ad4524831f03a6179a1e5c20d073e0f2caf68b77126e29221e5c39f039a08341138a4906aa24dc1e58b771082085c9178275169926de39188158f4a544a13dd22f1082205443a821b16ee09ec3d28bcb136e2f1a13dc5b90b6a1c8c1e08ccb241e151c5e28e7d176509d613d827304ea2ecc056861b13e211a45e449bf84761fd42bd49bd82ba073c27149bb8ade16c42d7805f004526d6390875484f7187c13d49b3839e53aa4d8c7830eea1c124d7c2e303e926b628f920a9353516402549a78b6207ac2c886ef23ba58ac2fc857a934b0c042e8d4170165173e2e885530b9d26862d9960090cb219473f401180225b024cec0111921266e008964482e700440b94999802259924cbc01126e5265600895ea93270044b0a49918022586a4c7c0112b752636008962093170044b12498980224cda4c3c0112c6526160088eaa92d300444b4498380224de24bfc0111a3925f60089202816f004405b497b802248fa4bcc01124a923ee00888fa92ef004495149758022491a4b9c0112465066e008819a92e30044914496f80222a524b6c0111915008e00880228af700442bd4749826e532224dc67509ce126a00fc65f0e91003e00f800f0255259e0e9910c928706ecb87490f839e250a466c1d7079d1e5e3cb890e8a27144c46649618c365c524aec2db2d0524fe0ed921689031644240457783aa24fa15fc577057d256e1ab96f292af1e8cabd44c58b6e13124a9c6752cf900be0178aa6855b076c15649518076081a4a7c13d2ccd2536360960a92971e8caba40c3802209ac47e80c292930ef4920494583aa4f424a1c795272525063ca94ec8c8f0724323418d83a60632315c62f0c5524fe28c854a857f1b2c15f493d870a55fa49cc1652aed24de1a48f3a926b0d4ca4e492f8ef60cfa48cc1ed125e24640f49050925314b4b2a491983d207b448c893d070e24a2491c1cf0a9d24660f781ed12324aac49b4919925e24640f481ed20a124664ad892f049a07bc0f683a107562464a1a8922925309a44944933909221d49b2492facea24a2496c7950aa123f647e894c922b0a3c23848fd925a23f405d95ff0c260a341488951125224f448a81db126e0e1c486c60b2bc923f648688fd03b24c4449e490d925a2454486893d126e11c41c3828f125124ae92484d6924f02bc98a49218c32232a48fcf8304a63da248dc1d72b3124664b089a1072a263a48ac1ef03da0dec1be81b90efa57fa489c1bf051524460eb95f6921f0e2c89d490d818e18ccaff490b8c32565a484c521255d241632985de920707bc0f692aa920318b414548ff87aa1c2436383588c93004432448e58c66553a464c4b723dd230613e829690871b94378878c8fef16842c185cc8fbf1e0c3ba87028f9b1b0c2de474b98d24f5462c43c98f2e210c1e445d780221c9c39585d68e930b7ca0e45298a2214a428e8d008d4f0e5c63340cf839e)) (q (ReplayFast.packedGroup 6 0x1294523435b882a0d6c0a594ae8a73350c2508d32882b082c3c2814b0eee1c14383854512190d6e105814b010215142a18d251ca20d6c26a84d708061b4c01584151b521226ad686570cba124c7214415810250bc17f8e43192257421adc14b038a070c0da81bd1c89082e1058d8f19160d6c9ff814b1d160d7c91d8d5486bf02042a2854314e229d423c8a7286b7082c6c793ff02960c2c6458db51d160d7c20184a306b50d7e0a5820b1b1e322c6aa93ff1d1636d473c853909462a621adc0811b6a3554074928f0b0e3a6a105c14b0b7e32b40a7c14f00da4ffc2a280350b020d6c6998d350946135426b840304150d6e01a806d0a8a0424205835b09ae1b4c92b88b30f8e215c03588e902a2128c721435b838a070c0da81bd1c8a3a2ca2f954682970d7c73e814b1a2a110469786bf0a86151c1528415001615c421d414b86be0d6c6568d8f1cfa02040da81bd0296347418393ff1afa064c2448e5a829700d40408bf71b121dfc3bb85450a8603a425188e910b2135c3ed86f9023a05e40a545c397ee36bc6c4435f83860d6c3bf8777037a1e141af8703060e047c152820d001a170c1bf96d88b8716543bf81bd0166170c1c0435f83860d6c3bf81bd0f0a34741838595023e0a941af8205041a003431d833e9a934a5419f4d1d9cfa1afa4e0c4170bc91afe0da81bd03261afa48ec58b080e3cea1adc35b036a39f40de8193060e1afe5fb8d890efe1ddc2a1814a86b7164c73e8bf71b121dfc3bb81b5037a150c094820900120034133819307020d6c37b814a86b70d6c991828f25290d6e0da81bd03262fdc6c4877f0eee150c0a581c30f0a02cc19f835a8ba315ac35545399dca39c2114c081244a350a105c6d327320f72040c539041608a404085d11bb2381c6c145d1841608a42a282ef2686397a040c20b010208a42a293431ba514e6105859104521bdc68e8de51c0e389a105c0810416376c73582ef1d3a08a49378d9b0e023762105c2290a8a082c29c8c6d1cbd14e60408dcd05ea3da2105c08105e20bcc7c7808105e208a42a28c6d1ba5020668e853901024ffca3c8e348103020468e86be810314e4166877f037a150c2a380810702082c2c982090016003416480b30ae2366c21d84411d11082e3bf81bd01020e0429c85d1195a00b448e8d8f045239f41058e951c16350c94380e903ca01fc08492fd11d12476114811708963ac22e8c77f037a02041c085391b36082e16685950ba102061058539045239f416681b5037a064c4e08d8f195a02042ca85c384ce0812040c227059a170c6cd80811b4a350a040c17d045239f4084802d01023a54074928711d2213c48e87ac93830b341338128841714e41148e7d059a396c6d68e6b01d219bc4e08d491ada51f472c8081045239f46d685391cd6045c69380270cde0b346c7811f00da04240f187b910064ec418c82c7001a099c1054d498a7239ac2ca82cd0efe06f41c085d08a7308a473e85450a86352498e8539195a0bcc6b685430a8a08a473e8d49263a14e465682f30896399a6d2c2672431352668e8e1505e6369229cc2cd0b2608a410480091e3204a497d8e7d1e6614e41798e5b1a4e35b472a8e4901d212942c5804907ba213cb3082671bf514e61148e7d1a92112c6de422984520b3429c8e511c720bc41798dcb1b524a6c6564dc19ec608222f8c019049114e61148d1d1c1e070c3c28dc1023e083419e91b10a7208a468e8e0f0cde0b343c281c31b82047c106833d058e003416285950be246e26e0c229038a070c0da81bd191639122f8c77f037a17c268ec229059a3aac16d82d905ae37047d78d1d1b5137066e08ddb1ebe38727d7cc6f195a3e3e6ec8d4e9d5708a475582e11c7239ac7038e5e9d570a847554f5f9ca25a9c6ed4eab845238e46d68f5f1d563734b538cac9ebf3d7c7b4cdd91ad93d7e1148e39059a31be37b8591270a15ac482422984523d7c91d8c6f05a60b3c6d64c6f859a08a46378593041200347af877f037a08141338381016648ec70a82e51b493d7e11482cd18de3d7c17682e7253636b27b1c009244d3d7e1148c6f059a4a6c6e082e51cd531be1148cad05da0b94637811f1cd531be1148cad05ca0bb47358229195a0b4c17282cd041a0d0470a85950f0a070c19e877f037a19bc16382c5001a50ca114cf5f18de047c64582291ba531be1a0853906821e140e1820d067a31bc7afcf5f1bb60b9c6e64f5f85d60b8c7354c6f868246c46378dc7059e373279dc2e1259d3cce01a802b1a3114e679985391b520b8c6d64f339b9636741728dcc9e3315142a385af08013c2e06f93549e0f290c1a78b929aab07140e181b5037a3552772c4071a693aaea4c8e6b05ae38d2752c5b10bc139f6b538e1c9cf315142a3964a9c93349c2038e54800300d40004e3b8a8a151c209964a9c67197432f8dd128f2371a711c7fb1be136561709604907f20fc5834d559c8a34d40a88db49a3b48ec6e54d0d801258ea648c6570cba197c9348e2299171bd420b92a698db1c0426b4109808e01240844bf7888e11246ca48ed8a3e4f52475c6330a8e0f14a5e483faad22be20d1c8ed107e23ac44281a29797002c9164bc58d421a642bd4bbba86237ba5d4c0f5060604aa5c4c65f0b0a1d042f78693119e201440b816296ef3ccca134b4d8b1e00dc25092d29573) (q (ReplayFast.packedGroup 6 0x3b9c205908e9c7300640a34e358dda1bfc0844e339d96102c7f54d7d9afa3eda713c34d1521387648c89711029385675d84071f39383e8b084d89c17440c8a186d9228d381e22c92349bf74504254901e9beb51cc08e4de987ae102cb0290b49bcf3ce420584051e4112ce6f384b31de9379e20284071ded36263d48bc5131a1c122b6c56d1b11376ea9f8fde9bb3578c7d34a1194220e5450d42158db215fc10a44c1898a130420e4dd3902a1dec00e4dd1a3aa3f2a6e7c1511e3537362af822293bf277c7db48c99e3623248a64dcb82a240f26e3cf1502a2407a6dec4bb1b6b13ec2984225841a0224040896f044936be3d287549b5b088c4cb896f010136a63bd87710e09353e6d48d4f15f136a61d0839f160d36762a1920f0a5d2c5e6ce83a1073e2c5a6d2c4af09ad367666683ab15f9366e91c839f07422b026c7c2b700453626897840b1e21360e88582f5202535f62058ebc85830b042bd4d73931a07126b6cd2b08c611c26aac6510af5353e1d58cba9a8712fc1fd4d3f801a347a694c0470b4234a269ac2ed20f5277e36c8fba93a303d401149cb9a6a277c4e881131395277e087811113bd34d64eb8a09021a2782081c1b9037e040a699c0b3058a04f4693443b933610ea30fc61f275134be4b684ce992708ec2fe40d79926510406b4d2787b60cf42d685dc9a4b0dcc1344d1f89120b1a675c4f7087509466758d1f1f8a09448624d1f84a6097c7be4d1d8c9654ca21dc5f7087513d627a89429a370de412541778e4205da68cc25d1a2b096c7f04ceb9ec2420412c9052999705b40114cad9e2a101c8964c91870e4c4a4d1d1f7141d0f2e4d183cb1fe9061e088834f0f460e6c0c34c8b81860a2a60ec27d07b12326884946f229e1b642bf82cd05fe439432f802b08164474aec8215094245248519145227a03dc60e9131081a232260ec6d90afe2ddc2578fb9092a1104272913480b3016402a80809837102c94e4bf786e602025a6d161092d2a6601d943e94eb162c96f457985c215e2403c4ab1126201c2124a73803204aa4d7c9af093a129c81b49afa06241124d3c08f010126864d08c1b0c0e30724d0c60b0c1e33aa27ec437086a17dc27e466b8d8a13443854669ab663b9a0fac6a503ea19a4335854483eb57e435240578b1207d2001c00300ad25d60019282926f000c4d3490d80062682324c0030c91210e001884289e3000c27848e780065a823fbc00329991fce00194ce8f1b000c8ec47858006552a22ac00308a91dfe001917c8eef000ca63470d8006567235fc0031ae519ce001962c8ca3000cb15463b8006580a112c0030449170e001962e8a8f000c6f34545800619422a1c0030e1914e60018df48913000c339447380064f0a20ac00327990d7e00188e68453000c66541c78006490a0e2c00312e906f600191dc829f000c909414b8006476a08fc00323ad03ce00180f28213000c3c640818006071a036d0610636412a001c14f292a000a019c25b014900be2b585630bc1000e0018d3524de052c001806d005e1b4c01986f51b1e047c69385830fee34fc45a825d0ff626ba019c6d30296000c0408d43006650bca3c8d19192256b2019c0031a86052c69985390cba08a2001c02f000604241a087770a8a1e1449b926e800700bc1a0810900da02045fb8d890a8614bc2988e9d037a05e42c681c51aaa36d49fb8003006507163988081285e3a2c32e8b4c821304240a7ce9b0896360a084c06d191604246c7414b8a8a100c26a81bc80db052c6e9814b1a3600bc937806d02a21b4c040835f1b1e38ec37a8dcf1bb6101c71995ac80db49bc369814b1a3602046ce81c500da363c71d86f51b9e376c71984a1080e4472036c14b0b7e04147c7402f829601b46a78d1b005e053c04084150da61c0437c8d8f1bb2376c2058e330956447220ad26f005d01b62448029005e053c04084151b1e01b493784732951122624481050b85122668a802f029e10546ec447388061b4c9ae435f8102160420595d51ba24ffca3c8ddb033e371a084c58f01020424205920101960d7a20ac70124dd00be0a781bd1a6a052c6e98547005e0d7c7518d8e86bf163c040854700da52443f987b328c611c20dac7f30f66347a017c1b508d6032c0de8d350296374c01480810a8a151c2c795b91bd249ec20e85b124463a746c1802f0ff2215c9f084a109563a2ca178db4805f00bc72f41b5837a34d40a58dd30a8e06d4040854700da0424a48858324021fcc06587b308e6172a0decd35037a102c6c741bd880606f2114c14b1a3600dc11442af8cca0aba1adc27d04d1082e2b185de838b3744a178d9c838700a49ae41bd8a8e51320dad44d1b1d053e0e281c3036a06f40a78403295239120a7c1b50386082c04081c50a8a06f42a18e45029e322c728926f0da612220a7cd8f029e51da105c14b1b9634940e281c30a8a06d40de8e4509ae36a4a178e4300520204369820b0dea38ec7288e3d0cba101cae8420b805202046c7806d08164d720cfc58b1e75052e1ad814b253638720a5c545082a24340a5835b041602043bf87770a8a06f43c285430e0e2da46aa8a7114ea29dc539835f033e3a2c536947906fd10561ad820b029602043bb87851b1e1c14a3b94a716d10d6e105814b0a8a10541ad84d71aaa151426b8e9d1b6a150c188931d1d16) (ReplayFast.packedGroup 6 0x1f268168af715d60e5458146619de6096475e446b8da2135a1bcd1451a2a4242123c25b1f51091612e825f1f3504565c993131755028612282910ca6198405086c70f5211ac234824d01be19342e18247022a0814434855f0b2a002438283fd068212cc13bcb93261e2eaa08ac3571b525aa408a4247923e3ce2122c2450ca6028433087a908d6093414880db0c9a03849c48d7d0229091623482270ca6198405087a908d6093414880df01b6193407085c30bf20914123904500260fec08a903104ed045636383572dc10286126811511920814434846908d6002c2b0843701420d641bc411581422324126866108d611a408a820305f22fdc3768d4f01c21f248fb837d25b24aacae796e69c03112c9904d4f849a19843d4846923aa29ec148864d01c250f496c920f0a8614d25fbc8c9022a0c1c17c824d0406198405086530f5211ac23487030ef60a44070881517ee0df47e88d43a28a112c7d94bf7849a4754a1e92d906fe05d4b73411581422324329824d0cc21ea423581151c4e48ec34f95912e1a353c7da47c997262eac6488b8286f34ae48934115849a1c2491d869f2b224ae4b868d4f20a50286464865301be093433087a908d611a414880db0c9a03843e483790966380436280a1040a0d642ca87048143194c46480df049a11a423586610f520a4406d864d01c21f241bc84b31c0212dc3628115059a2fdc10182f9060e02825fbc705003a2d1e91d959114f50de612683791c9d1f2606f824d0cc21ea4235846917ee12cc7008b470d8a16543e4870a97ef0a4406f824d0cc21ea4235846927122fdc183955f168e379c1308ebe97ef093438586c51c023cb2464c46b1c16232406f8edf174a0d641294ba596b62e4c1a18b70968f1ea4381878717ed2326705846b08d2089c14888c904ef2d6c5c98bab174a2d1c1cc82769193382c06f865301c2193406d82910cc21ea4235846906b209346a188c89c1711ac2348e0b05223ce2775cf5b1dd53ce65c98bab1e724c4c127825504ae3daa7d1c01304393ce65c98bab174a2d1cad189569c17382c06f8edf8ca6247a707cbd926262e8a705c6610f5211ac234824d0522037c06d86530c9a03847058d43a0620de67e983c11a860de431d88431c6a41fa6a1c0031a860202705c7a911920934aaf90311fa60f045fb83090d3e4b646cd4bf78f521c0cb1e8f3891931c2c92987870d8a18ec818466188d611a412682910ca6193432a8bf71f46198410288690abe1584004800b244e10dc7e583631c1d198612680e101b6037c3308edf1192136c7054de98da205146f44e0b849a3f2c6f591f719da2b248a290bf04b23eca676d235250923261268203247600f417f91f1040e157ca98877b0fea0df47e888c909b2382c3078cec9dbf47546be8ede9c6750f4101803d2142081c2af904e8cc3093433081450da235f4259919f1bd30cf417c92489afb4114a1e4661849a380472741158cc24c3410340a194f62594ac887310eaa1c842988179014204547388d7d04aa38ca6becde91df1045613082571f06102c75b40a1822a35f4050860d9e36102c8a640a181421834222919920393e0e13082571f0538061fc83fb0abe380282ed05d04c2095485e505da212096485c44b39d7e12cc12c8de6a06f14c44da85369f4740dc235836109b63e8a82dc20510d2158400584369bd710cc6f584349f47235c85d912104b23e8a829d10908963e6a727cebf1bce09842b64bf781c2195432680db052211ac2348e4f17ee136c82a4f398ef618ea5fbc24d17ee3ce482291d51dbd413e2b091eca08b0f0c0a286d101020de40844f39878609143c285f91e713d7651d8a4106a229425fbd1d5078609347ae8edf028a2fdc8f84f5da3aa0f0c3c281451dbf13647e54e4fa06e0d8446b8252923f393c76f844b0816247a727ce4f08163baa129d5b704a6096482742539eba094c7bc503786c211a48ea95f0a0633ba46f3825f1d7d2bde1c383a115ed40b61cf83ab07263282809c05f132d3f4e12282430ad254f27e8cfd119760e5464a4fd187420e1c6514fc98ca2122418a4fc387320e941d38b028cef19dc1874c8f8d8a051a641cc8306920d546474faf8bfa15ea7d3c08f04913e7e3958727125d2b4e3cc86e094cf3c0420390ea944f2b4c513811314cd3e3e2c5858f0b0e42627bec6510d553a2e3c187750e0d053e1e08109029e3a2a7afc77b1ebd3da6786840722213d8e4c687029ebf17f47284f4d8e5a528a7a5c52f14f53cee2de857a9c73004c71c4f39865e0422799c67324c93c8600183fe9e33016410e4f1189fa29ea77bce5102113bd6838905b05c23fca75fcebf08163f0a772c56b24c93ac6797840b23193aae363835700393a8e3d285c29b9b21a410280091b9927a64e6834913d13a761a48b7e9d3708a4111432d865a04224d7c4a9135d3a564d784ab23053a2e393857a8d931b24366857a9d1306940674e7d89b6389e83f84d487e30fc42de4c7983aa31e2643cc871c4e334a4eac1d513a939e600889b09b97372c7974c6598ca3b12221cfa91f3e110c7d24e71a08e102c76d4e6b894612ac7ed4e678ce6397e20a92649cb73d5c2508f4c9cb311048164e559eaa10fc7a54e518d9e1b2c2bd4e49849215c41654e458bee0422721c5970af5054e0a9947e9c7b1b9c37981089c77)))) (q (q (ReplayFast.packedGroup 6 0x1942722c5f31c894af6aa792bc8bef17cc2fb8e34892b139424a52e5a8ba28da96fc1dd25b12d865b08b6514761d245ac4f5d9eba4b7c1aa938ea5bf5b545d052d59d460d62969c74f24e94b3e2e18e9aa59b17e42fa8e3c95ab2bec9b28ad49ec75b1c7b15239a4722e7a964c76526953bde1e18ef6a11b0ac484652c1ac9e38a295fc1730a614af644f8108a5771e947b152b1aa9e10dc21a87291c792ae621b84350ae22ae27eecfdd02fa40e2953c52d033134de69b8ba2a46708dc91952a38d8e25ea94bd1f12d561cf2947c5690ac2178281dd03b0956463a943c7890b7a0712941c169225949d63bd87710e0549be9379464a4e338a4b279464a4df593ca3d420b8ad6082a8bfc49d22fd49a65a0834914712dce5228b7306922e5292ac38b1715491e51f838b14a5490e9208b9727ae2ef2920cb87172e0e2c5e14ab7972e2f0c1d18ab6992b0e8c64a523f8366064a91cc5c7174148ce10c857aa46339444c4522d801a49c22e4c5810b920f72914c0e7117148965e5803900de2624b3b9484a44706bc0c949bd8a1626f25c4c2db1711068e28781a29f870754a0d49999232266256cc60b28412b0e56c8ac295a33f0c5684ad987322b62403c035100d267648c899c9323264c4c84d9589563652393c03d26bd0ae639382b8954f0bf455344c580b6131290bc9190af508a61068228a42716e408448b983c622e24a2c79b12891fde1e187f6a41f1b44a5a498383de260a4bdd52112f5482e1b08bcb123200ec93c8d151a9d45a69e491691621480e17782f1203503260648080858305b416050bba242448c88190d7171242ea7d7c9191f5d48065ce8b65069e29328f6ccd50a4a331a8eed5550f2a336a8edc33b2a4225ba8ecc3551565475e21984350ad2473e0099226a3872f045cb91b986aa291a783cb9d17ae0d545264c8d9e0e2d6a643cccd07522bf262fc6792986481a62dc337067a07bc7284989aa42262261acc35189e317c630970518b5214e4298610910f221c643438384720e0a54dcc8d15360d2465a4f2997823ca45cb42c192320b041c0518381fa020215cc2b906f945f6a448a46a2ef39342258d62a2e719bcb144d3f9a7e082205bc919016d2ad655a8bb107462e4a8b8c7a90e0945be2258f0c9d3b45c48b74d379d3a294a0aacf6502a92bce5798d3718c20e3c64d4d379a6e0e6c62a4af395fe34dc5795171ab060e8c1c48b90a2df2b04ad28ab2a2d3149c2958cfaa2cf0adc1bd415597b229345de8b9d02aa2aea89dc759136a14c2160c23b05820dfa624c4ef0a691a9e3538c4e927b24f46244ca38712328a7d7c9771f5d411628f9044a273263c9444f259e4a3b0421f8eca9e4b112c2208f24a25b023c1254c6b95ba31641d18c6aa18b105447350b99482537451250458f2a4b24a824e338f2a55049754dfdab2206626d8c51f0a323332531d4f114c64e3c60740dd94c230bc1aa8c0a81b3037406c8080980b19bca9846c98d920422593cc031b61296652c8a5a95a32b44a8b8c10921f0e5c4874b238f4e1d5a420d12d1815204e60c930f180911a653d83bf812210d2149c66d06290a46273852e81432c9c05082931656431451b8813167a1e9c1488aa907120e6c5948b252bda1c8c97f8789035a06e4751904521722cea148c2930142204c59e8b2b05222c8c8628469166e2cbc1df8b25070a0d3c594921526de44e442043bf81420a4c5958813167a2cdc3d181d3164e0f0c48c83bf079e583c1a08b3b1ba61b1c32443bf852602844098b3d0f122cdc3d38b2b03a62c9c1e188491082227491783bf026e2ccc36881090e422cd46fe8b3090272c9c050829316560a4459190c5073a0e8c1c58b2515522ca40ee81692a4a0ac43b8877d0e5a1cac1bd8b35259a089c82292d924b611cc2348b33166204147198503025e2cbc23c936310261f7443f8d61095a0d0433e830e964f0a4c0508b27146e04d4595834903a62cdc3d1921510922104917913b077e2aa49738b30877f0a4c0508291164643142348b2f26c60efc11383692a6944ee0508293166e2c9c51b8b2b069202841498b2b167a4854424889d03a653945985139844e568289ad30f185d29969878a6094b329941c58a58a25b53bc618510f87163002886c1210246008a568c39d07362b42862c29301422cdc050829326262caa861cb2b167628dc85cc355216b2cac59d8a371666535c5985099965628dc1a48b26a12f188c3128bc513613d369f784971e994226106821f04530224114507ba86216bc9f883fea0e74924a18873ca0b313ac2974bbb97764922828cc9907262bf2827c1b7012a25ba818c39315b540b697c8b989c4f147c713501d862a347e24b903e95b30e1c1cf8ad8810f0e040b68d1f06f9001600280869fa71cb4a804fd1878625bc011808101fa0cfa7c2ce3901013dae24c873c96e3290c5d88b7116b62eac5d3813529053d965268b9d06922de279cc0f3024d3b7e76f8ef38a42146455b420f973a2f5c5c58abb0f3a083a76fcbcf0a2a2aea727c35529ad389e2958aba8d9b1b342de43f18d9a0fc25aed36316b9259e09b89669c170f040404d7d923200443aa4b1d8d0a2e5a282c5051639353e19e833f05f20d8a68cc57509b134564b7836097ef41447c2825504b6416257bcf651a323eca48fcf7904ae3e6a464c1750a61) (ReplayFast.packedGroup 6 0x4c3c5ac4ccb85025532661c0592645327e99180152cf531564bc8294929b25341ea91f2929b25347ae91f2929b467462a89630e1216fc4a68b65193e194c5b34c9f8a0656543048daf16d5253662a8709025225348f94c5598aa47ca264d1e502b2131c26485b92971321e1e2829498ab0f549c5837896c3186cac94b078b5e178255cc0fd07012536b69907505ce424a478cd8320c9237e07c82c887ab4b94592434b9f36419412f910885bb182c93f404da5e2037c1ea8361009a0a5416e921905f225442b0803b03d22f2c916829f24f2482c68a80c308ca1fd49a991d50492593c1a596e687ab529416e804d24320be408b8357243200ec8e39275102a4ad44a8856125e2037c93a87df052a2f2c916829f01861194145843704920dfc70f8a7a809b0b7408b83d501be0132294d599079e54b468245058a52146c282478f98aa0e2c63f46c1a6f2327c1cb8cda8b5355c4665837a899b16a46438c5c852f2c1c65d83a915f1013616e811724f201341b08363241637a416682f9060a1dcc3bd87830eaa237c03b8403245a3ccc81f8f0b2a121f2c01a83dd10b21f6c14b811d02f211a629b919c852f039c07490ee809b0b7401d806f009a013c0299279245a01dc13381170682018446f96071e161f7c93a828b053a1954944878f060a3ccc81f8bbd261e330c6669345148d0a5614a80a1052d0b7616e83c306c211a437c888e88d30b741eac3c306c2037c3c383c500ee0a7420c83d485bb037c03b841908220b7423483611bde0d041bc90b488d3037c03b82dd053e10642328bcb2152037c03b841905ba0a7c3c78f0b24ea20541ea86c1123219547b1864d0b8658f42328295245a4994234831511e249cc8879259272629ea234d22d00ee115455c86b1047e11a41c042dd85ba037c03b841906c20d8c1a0894d2d9e2d8426684651b573f2c664d1d504d113367e4918b0d46037c03b841112323c2c14e8471018e13341344b6185ba2d844a64bc5886e3f2a5b0c0df00ee1064b67841106c237bc9168cb915472764a8484a308963f524a6c2dd01be0d841b18bcb12320d045518b6100724a4c9129273129a0d2c9f2924296c3037c03b82dd06c610441b08aa312323c2c1a094e32ba60c5419482b524862d84326835f0b7a390a5b0c919053a11c406385971e752a8e16e80df00ee106420883611bde0d8c9168bcb203a4a4c91292730ef61b2c9c992651bba253423284351f9525361b180df1e16165c9ce44cd84fa3cea16ec0df00ee106416e86c51e1610449c7835912322f2ca858039099a06dc263894d01be01dc20c82dd0d8a3c2c208938f06b22464263922d0de61a84551864d051e4ff499b4aa38d42037c03b841112323c2c5e2829c929b5bb493a829d276a510c18a42dd81be01dc20884191796246478582dd129a1d241ac86c7153a1a744b3829d0c9a150c9af826892cf1b1c7ad47498d3e49d440a42dd96c22a8c7d780df00ee2f2c81c82dd08ca4ac453d42dd80c20d0474b80df245a37dc03b841108322f2c14e84710e92415c22d84391c7a47ac16e8dab12ce181c6644b6181be01dc20c922d154637dc7d78cb92d6a0d04030919b205e37ec5b0519b95463ebc81cc0df00ee10642088bcb20721194854d2b11f9540e614e847120ae116cb528e3c9bf70bbc6fd502fa05e127481c4faf81be48b46fb807708321e3c7d783411f93037c9cf4faf81be0a7403b8411083248b481f847120ae125467ad19b2d792a8e06f8faf24e64e4c06f8077083246724b3caa3199a259c67a4faf81be01dc78596c706ae0b3436984110832100c9168bcb12320d047d786e70de632e45e2829d27fa119432687cd256238f44cd814f0a5e490c4ec96b5230e00dcad7843f21513ebe06f807708320d0480e939f062a125c78580df00ee106493a87df2d8e0d5c9168bcb1232119432a83d515723d8c7e484550d861ac411d84351f5d4e7e14e82690466490a5e2c69912f238f413485f904fa1f345e2510f81be01dc20c922d1e1600e4184929301861f7c1454f5b92f2443a659d3d917ad2c1e1ce839b160d22c64588268993733749ea8cb28723326c1c88cd495ef4f545c5838b17b10de61bc8f5b15ed0b76848903d05ba43e29cec29d053e0d8448c9293244a4e7411b8e509e7725e414582371ca23cea9ced22d1796246401c929305f625bc0619352a733030c4804ab9a45a2f2c29b852f08ca4e648ea8ab8a7333824998872505954e4e01c8191031e25d29c7c4d11bdd4e26ab680229eb70984b454bf79eb62fda887d31d0389418e618910f18150f2e83183caa6f32bd4580518b856a5602132c0a304c943d681c918b100e43d2911c1b724454dce1a083db22f931ce0f789968e9331cc63b8c5d0e9229c29afd2cd04954d56177948ca6974f041655347972e4c3c5de4f5f8f063d7a9a1d67909ad4b76164951d0d7d460e01a92dc81f303e48c143f187e225c299bc3f111ce266c08453278c4a16f2990c0f302553a563c387790e1526be4d78e94a63f1b1c3814a3d947a0d0c52051158f0e1de43824443a22a110a72ace551cb3112c72c531d84321f32988ce4508654c365ac930f16c931a6634930f18b1317e62f873c89eb13d4862530baaca19bc705c0fd01f2382c16253019c8a10e297ec7a50e094bbe01d92912612165438452ebaa3a)) (q (ReplayFast.packedGroup 6 0x1a846e988cd247631ac13b81551a2a0662635c465081a1f3444f912693d727dc4f6838b13d5233622986530136028448c90970d4209a42fc8d890f9a10347cd84d4911302844f481d9240a034c23280ad2572222451c415582aa31ac46692b4a02b593c2974d15a0b2449a499c6530136028448c90970cfa374c22988430e1e24cc69b909922fa3d944f4851b03b2183c7194933a152194c04d8919212e114c421829504d61a841238d150bf236243e6840d04ee376413089329f370fd42374f7da62629024f4c9e913d903160a180c49e0b12dcaac4b5580ce290233bc67716a938568b084d498d727b44f996d713ed219670a844b1ed10316062957887cf21941f34297852e31aa4eec9ed13ba0e8c4fb4ebba2de3aea515ca2b15ce28b41a68b0092673c142059106811b023421c409b813624cc46b916109b2114a499c09b0c21233698790b90f2a2dbc03394d88c23136c8f9409b88a649fc04d935308a60a3c3298403014245dc893956b08ca1954326840d083e23343e486110b2a3df2308ca970e9e042491d87310a06093448c863703fe135c6e784af0d9212e42f490150afa184445b87af08963e6a466d2e50c3e27cc5eb8b4f176a2e74aaa89331199187e476879513da2d1430f8b94a6a7114c93f809b251a09a2827c1bf209d4d164fd8a0106aa273a82ecb2520ba2daa972cbd9256b4c3c5d14fa582a2575254bca970892112c8924a979f52111c7d247c9a51226d4ae7409ba68a4ad4326846501420a54adf88d71eba4b9454b828b17ee1c9c18081b9036206fc0c98d4f01361dec94487c8a68b4ad499bc2472151284e9e091f72b9d198692e91f7077d026e330809a942328441d08a12a5cb235c8508f5ca56b11948ea8fcb251a49fe93f88d6a51b11948ea9126a4ff458426b526d807a58fa803c2db05e6401a509ca1b070e284a934c3950742325a921c77b0b7948965959313166d094e12990a89b9f2e5c9ea8bbc829f24640a7877b27812a5e46b8a9705291b7646c86dc8cc32dd46e78b7502a21982905c60f0e26411282ec3ab1559405680a911a952f244c19b4a89a0ba2a5c1ca8a889b1f49b46c7837c8e93004cb52463b851e50c2229d1f308a61ea4329870b2d86494c2e18e950d1e45f451e87491a6e1b143d4828f1eca1e5428d8549112a21bc90592b91e5a2ecc31d520b883a11941ef8b732dba4cd49344453a3e61a3c147865301423c1c46b91c32cd642d42298bb7abea3cb42db8bb388b23f2a229c1d9083a11941ef85190a96226444a888510de3f2c20f845317662edc97c8a44a40b5a3c9f580ad169147e629093d4a3d724644b89288a3c7491c52051a3ab1a28f28cdd19b05d60b54770519b9e060b447765137a28e128489b5129888e4422801c23b0af52d561879469062d017602e898890a7161c42983dc947b28f45aa4af597ae2e741a88b648d832bd43604f158c0e379a758cb390c0e2cf268acfa92252427c8778f0c8b6f467c2db4b75a0063d2412c902293932dd45cb834316bd2536a0593ea8d2b16bc790424184820a2a347c94d13923c5468a8eb1166e2cc434783d716591a3e3848b31146e1a7c59e851b059a2cac14f93d52132466cb54946f0d1e1a5420e519b83aa2cf4a72889510de032c2018b3d1672107423383df165e181c30c845721223cbc02181f2a1532cdc9878b2a9e1318cc82b80c72bf9345678a89c9129a0b3475886d30f525b0c92996e91d26170c36186c52132028431b8f092d5a100c68a90a9040d3f8605692109e2b3f8432985e5233627244a68b2d16723f2c22c8f152975466ea268fe18b7e27244a68eb10bb62cdc51b8b390f3e07542a8889b117e190478ac6071ec62cf2758c9c91b972cec59b8a370f7e2caa632c4f501012f162a3857a9393462c5e28295139209ac7f04bc5978a3ac44a68f1506f23d8cb318c65228a372c890ca5307422902632cc6527c53c568fc91209b8b394419e45b7a2c20fe46e285b70679371e051809f13b92f168c58bc51b8e3f841358fcb07b242fa6e3cbc5139342fc4e4826b07b23f2a4e4c9c91b8e102c78a44c58672131419b4fe1a31a3cbc7f090af21df027c95449c98b0e371c4e48f150c161ff278acec504c23c526e3cfdf04c2450a04dca51149a27345128a45251a026cb7f4c6598ca09846e34bc59d6217941bc91c7001659bc8778467178943be758829ea0cb18cc8774eb19d62194c74986c70d8a1b0c4a696e906f2081c004906507fe3cb495c91f2a31741bc85f4eb18ca6462c8f995f51bb63ac4130955ea31742fc329841d219751247e550bfa31642fc8658255228942fe1308259217d462e7c08fe104ae3eca6dbd18d1b6e3cba887cee7081241f2877c0c7051542d64e689f506aa27b2854c00920c941be13e8294a0cb10742328400a0bb0e841c38a8a9bf737ec20e50399ca20ce280ecde304fa478a7e4d53124bd3ebe2c0858722513e6e7b692051f392d36497891f8bea17e40de434b969a510a123d05d123e3ea2122c2450696091c8374f6392be1e9434f970a9c870a7c72182949eb747dc9e085309c87036c145469588ce49ea122c34b048a59ca347d58d22c20c0468f45558d2a15543474dfb88ce10026f4d49b2345360e5b48b6514761efc5ac4d15a23e3c2483585cf26b65242682c23f052928f6b6d8a3c99b7) (q (ReplayFast.packedGroup 6 0x2c7a2f8cccb0be1328615a8e51067a25e44894aff870e2bc2575c997032d0e361d28ac3071a2baa55cc399071a0e9c65042c5858e2ae41624acf959e0e941cd8c0a959f2b3c1cc8afea4bb03c42674a65a09e0cea52dca6514b517c62f88108a407103482b40fd858e0b1407e925ca0e33d6c4d750319586313c8188be6996314646588550a04b29545f787bf17cd404e8d391af2026065a7fec56b0d9654c27fac4a12b9134d6009822291e323c48128ffd1a6a3fd27fec2e705ca3ff2478c8f1240641c41798ff29c1b1dcc7065353881e118a997ca3916a20d545a252b59dba4d1a739c5211ce54a363198470a1af440c89182db21ad409617482e305d64092869cec309423b324d3c9a721a53f067e08fe51ece5964763411f807a047a93fd12322060bcc80b525795b60d5451442c381f20b0a28ac52b0a29495630c861b14d102560b38094a1d3002c21c405582b2415c02a421b857216a410d857a98cb12ec25c8c648eff1dfc0c94eff9dfe340620390e8953f2a7c2b645158a2a3402902c0092521477e091896d197945fe4c58ae4a2db1d94a4b4ecf8016082236fc79b0dbd328e3458bb0992b065c92d912c84570d9c1154c59805600d47674c5197b22e8c5ef87bf14a52c4e65e8d0c95bb314462c838915b92ac61c28ab08193317464c838f15f9016602c832b01912b960dc81b103252a2e539812b12de03d419f43b7a3ee0edc21c483f864e0ca4589894301010d9641f8ca3192a0d941cb883e927b5afc1c2839d15151a9e3538ae522da24f202ad431043a1fac02a84628d4f45b43538ae491130dec0db8888863f030418f5179ab26186c5a24aed870a2bb28bac0f908a945be9f68360a2970fd43664b498c3618645a44a9f98120bc47744453953e114a8a3c61b0231424e84584a1212544a62748080a24b0c9c725510787860a0c1958cbd8322063c0404c3b948257a45ce4a73801629ca346ccc5187632644388cbc8b1b163434681fa87930e2c1e4422182b2088477b4eed9dda0a726d1cda307652c4e040837711bd24465898afd13c2244458450fb92de0cfa873c7212ddd1dbeb08876e87e31df41f850b9a0ca0a7283acc8b0539402633992669a93149c2928ac0995f32bc8bc4ca3994632ea666ce511a91241e483914a9953477c6668385195132be253917e8f1f1e3c1c8c391073a0e146574a6d94da29f41c58a6e8f1f1e3c6304fd397b249545ce4675a3ee283c1be837b0cea530a7cdcb9503aa5c0a7a5cb79149a2f545ce8135093d3c8e17d9444925724ac1b04b1f963e143c58d4eeda0ca11c2770d431043e3c643f585b9036e06e427a84ce9cf3105c0ce4e5b9dda0b6c77040d1813a0342725ce4b1cb60b6cb784e5ba1f60b5c8494e4ba28e437c16f90749c1b1dec3c187870d91382e70582c69347268ca214293941e0a4c24c409381260dd41254dd98882112c8ba4c239846301c1c58bfc82ef087c1148723041a022410f821d1e3208a4009801502ed369e5ab8aad07122d62691c38b262530266048f228be317e41ba85f108a92b164cd85008d0f1a1ca7a8b68856f39ac72d4175a3ee2b148ea81752c9e0adc7e94cd5956602744f648419082348c66a83ab15fd348e1d0839f163d3456894910498d70a54326828a986310ac7284af78862008a4d3c9a705da0b5480449a7a04a0b4c87349338c1e1a4a457c9710ea9227e9978b9891130edc1bd81b913751c2e04589a68a2f03d435f44f18cde56321fdcde708963afa1fcc3c127de4c421e8c3f907f60ebe2b4851683830ebc1e84155897213c204dc70b0136194c0e086c72b1a1ea4382815507b604f405986a10cde19342e183752c5209a2385c09b03821b1c3d4958d0ca61c140aa83db027a02cc0df87a9052a193414583750b8507060aa8a3d02aa194c04d81c10d8e56343d4870507b604f40598a970c9a3672350c6230a85114e22e80808383194c04d84530c461ea40e091f3152e1b943a791770211114e0aa905325ca4c3430f851f08a6373a311c9190c46189473c461f973a0e745ec4453a61e2dbca7c8a40838336a4944415582aa026c32987a90d8e1c147558919212e1c2c8b084d50d42227c2e141558ca6055404d91150da6187c64381c126e60f5c95c878108a5187e04481e3059a18dc6918e4b008e00ac2d085810816495c9ae8d29115e3724180830b1c1a369c07387ad012e358a2acc3ef07ea13520aac09b0ca605546d487a90e12187c2ac8e7d08a7194c04d80a11ba634dc147846508a63d94a829313111222541c583a3069248bc5b98b41155e24cc5b648899a6e54149898895074648bc5b98a39248e24cc51244539eca54143ca889510de114c220878a8ab3187c0aa88890ca6026c3d485589113194c04d8dd31a6e0284232888892674e449e04889a1323d944f48795013e114a30fc65301362224147861f04ee52dc2258dd88c3f02846e9846520a64b948938a97251a107c28185370c3e284c57b8b9c919b30449878c309113194c04d87a902aa1c244448e7c8e8b1d14895874322492226854928d048d114e5b9894d13d1055604d867d0ca6246484b8933051e114c421870f02aa22248be489f9232119420687cd1336227c7a548898142374c69b8f6513d207643ca85510a36226c71991b3089622220aac4530ca6026c0508919212e) (ReplayFast.packedGroup 6 0x194c4e042e185c2492a0c2c1cb013a0612194c89f16dd0b763078c968307056478c81b72c0d031616e8eb0811f0d0404781dd018a246494293cf25b2488c0b3816b06c20a54196878906520be448985f9030641bc7d38d4f0ac24a820c1d28502f20dcc2ba8403030515d626d90be86530c54149832909b247942ba44d989b654bc26b41839c0225946d88e54818b023c0ee828d25be2b94911928b06c2060c17c8325065209a4a32803f1332031472d4183811e0d84942816b24462b9448c81990a064b7c1468341062a07fc133832d0f120dcc0c1943108c6086a1b9ce07246a119c7ef432d9bfa023e047829506c20cb43ac891901762bb426c82f9064a0c9c070808106f20dcc26d44d9811e2bb4196878906c202ec1a080a101c21364201846710e21d6419588c1010257b41df8e011caa2594af383932b8e36c430c89b289b3028465984d895db023c2fc4871851647544958fca8bf30d0485444d989b652fa196c08f0bf20be41a0829501b6038413584d908ce0cb4b6480a117f23cdc8a68f1b1f7243bc851432d852a02843d5836106560cb40408ceb189229ea26cc0e1052a02843d58361068211b465994bf09b249243688145065a359c6248a7b1c8a13da2fcc3151232023c05083610f56574c15a82b1064e0ca414a80db01c202042cb89791c8604242fc8fa68aeb0de4861417f99662bba047c57506c20a3406d80e102fe0be41588325064e0ca4134803f28ca02040478e5b081a3f2a0bfc0e101b60a342ba836112320d0418a81fd04ce05fc3ac8871081a50c481b85310ee60cfc82784e5207e4d1a438c759083a135c298814522521cf210dcfd117162ed45a78871179d05fe18a82670aea100c10d840d0a6e05fc6a090f484370c540fe83611232086c29b8aed1f693f469878b81168a2e54b828b9a8aeb0a341a083611fa20be413385751fbf028426c8cb31fbe450a7e8c361051a246418a95d329c609a401f83270652036c07094650102023c72d8fd1018b03147e54fdfa31a40ec86445758aea50c49244cdf8ac210da53bc06924c2337a537ca6f14ee074c6304fdd83ba065c0908123016d060e7af833e82ff05fc0c18fdc82ff407c7d9817f22813bc63b4937a95870fcc5614c978c16336257ccef12162413484e90a694df07540ed8a6e95df463457c8fde8f0b488c577878495f72fbc5f388ed17e52bbe9118472959740945b44ac7a26a303a1c9cacb07262bbc1c38afa87270e4c1cf8c96958725b405c438d95860e345639030818b0284206846d018a13629b9c4bb1cbd4d7e2258f1aa6b73ae42258f00986330c47af531daa3e2fb280ad3d30b993dae10593849ca34eec80a40b7816e32f2659ccb304ed381e0b58165235a381c2b88f6a87972fdc1e58e50a25b0a3489652d792ca12ac72a52bf9f4e0a2a951d5032d6e1e12950c773115d495e70082e3224d490e38496cb0d59251e4a3874f037945ae48683fe95f311148b54aed8eb23a7256ecadd15f20e6c57652399232165c4574a7fa95a29fc7925213a5422b4a4a1c31b16d913de22d8091812213dc4a151ed8e4636ba724c6ff0dda118c71a80911c9113be27785309a37023c4a185f91a3532ce65992388923124427d512da25a09a2599cefd080e4372189c497062523ce5958b31166e2ccc59488f31669464eb3c91f0a2ff1d443a789429cb702e472d51698142179282ed5512a653c0e048843697fb073c4d644f789ee10e2565cc0715960e245fe45d18abe1742724c4f7260113e639084f898bf317c8f84373881a00fc05c92be81f3023c07c83731c910cb6142832c9c1b38342674e5baa6e3f4257cd57315f10ae68e982b885af396c16b82f11e052b46568905c97f3366c85444ed83823ba41758c08877f13b41df4ac797f20e3c5634fe59c02259417894ac9dd731845f7839f15c1380670092d68f6f162c3db44d389a63fac2238fe489a7112c2249192871b0e3481842519dd6134c2048250a297171cb0842b9857215ea864d0c9231e2e2487b4cb3a61e32ca79bcf851c1e4f5c3038b9e84cb183c1324a178f021d524eac2ad13a916a61568f3703a2285a10dc37b037206dc8e981ff0b52086c02f4f8597aa181c5ec4f7796b24abc5b24059923225bc02c833e8ce319c42a24f37855a27545484e89870e0e845c849138ad208649f68249122536c66d8825504c2201c85b4db1900e3ddc12b8f9697db1d5492188ae97d33cf42238f3697cb36c48f649d583b227525f0cbe917c22fb44388be49ca32f9c9ea8bee9bd30e64af24d499d1248aa3a3c699125d187e3c887468a2b187c5b244238a2a108a3f5c21f0fd61f3c909408b849644b40458f849a8335248b44c8b821216f44cd4c7fa4ae2da25a0cb4118ee149463f4b418a32147c63d4a399682350451c4b0f961e0c5a081c28b0206322a5abcb5716d60e2c5ac4dbd95ca0252478cde911e136b69df88f09afb24648bf45158a421452509d1d5142519868ea8660925305ac49446318c624c72601c35725452e2612b8b8895732ae4601462f8c5e452a049c5fb012509063298e78817f02fc1204ceb812233aa5d2c50314f527460f789d096e32e945b84d338cde34ca69fc1eb1b592c7e0db8dbc937f506469f422583d60892260c143098107d62c881f49207240c4df45058f4a35f2211c4230a0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b45078dd3059a09340bc8aa523862764225852d141e235c8f291c3039a3f5423c8a4b2c862f4a552d671202e440c88c803726aa03a48f048fb855a14b4507822500be374c1668179154a2ecc18095631fe641a447d80e92306100c26d906a9767089402f8dd3123e2ecc11282cd0e6205e470e4bb3a4461362552c2ad0a5a283c112805f1ba6235ca2d91c3154a0c0481f84db081a4d0a552ca0f062e1d443a796b509ae2a0e9a191610da250c44ce810891f73fcc2519068855b0664112c2250eb20c0c9b691af0676017c6e9823d91ae2a5a112c1210246063c0c882ad0ad2158454180a123d60a3c91d891504d2026c11e88fb04492a0e091891902422a0c011805f1ba6064469782ad031e14b455282690bf608dc14e899504223f2c8ef84d6954b1c7c2b0856912320c2c133951f115e17f48d0843508ce3bb2541c05f1ba60ab40c793970e3e15a42968503047a09a418582ff2a3e247c2fe842f08e20a34a9888d704350ab60c8818f0246017c6e982ad014254541479299122a026c106863b01123c6439e84d71e5a1074afa91f2922b4e4ca52888e855b017c6e98d2f055a037c20c888f27250ab602f8dd31a5e35cc23882ad17661072156c52d00be374c697840d09ae464c48c8123024211c418f8503020a2454695958904d20c2c83a88d7142e08340978c3b055a4c3c29488450fba209c6b08a8327ba2a9248ac915053935ce296805f1ba6119c2198fcb081a135c8c995f09a5f136c624c37308ea037c62495f517663cb2624ccb3223d2f1646b91f2942f1d6465e91ab142d2bb61b1908693770a3c1254915a0ae24524c9d2572959034e069968f0b510f3e15683ce923f1dccb85456592323122162c36325fe0d8202fc05f0b260b1432985e50aca2704357c4671b55159602f85930ca616441628d2f123d0b1602f85930ac2157c2828723058a159489692848acb017c2ec9694858b017c2c982690ac2157c28287230d5e16443ac8781197a486c2ec8e292a3e0dcc231949f1f9501d684980a52d75017e32982c52796194c03a85651a5a09a416285df0b5e017c14e827f046a264c48fd21b04d238a448f4993aa36177cb3789191ed642c40918121235e26ea48fc29d20ae11c22b2c07504d2194c162966f03ba0a3464a8d2b13823f2a162c7a500be01d448c826924420b141468e290aca1a7c34b940514e6378c48f83c104761c8c5e2491f8dee523c1258bf915da247a2b2c7a5123236bca8f88af132616bcb8b8372858b194c03a8d2d058a09a202fc0751aaa017c6b980df0aca09a26b9c075007e017c3d28d5524462b9448c82691ae6077494292df25164f3c89689bb123e22ba6b9c07504d2017c6aa85658ca60b1648c829d046e0a046b985d508e9017e9118ae5254e01d432989190bbe4a54a8d85af04d24f2c714803f08c6017c4cb928508e101d6329807501be4bec9e590c300ed01d632980751d02159203ac0750ca64a44004800b001a0b146e28e818b5e4712162c2c51aab06ec91f42c58ca63dac37b86970dc606643a7875124464a9c48c81092602151c4bc8011264617d41ed82c51aa937166e287a52e16488c57292a70ca63a0420b802f29153a063d289190e0e501ca8f8daf2602264c23183729b8b488c95386532cde177c10584390b5a1264267886589ae3f2a2b2c07524464a9c32989190e6205e416681fd10ca0c0450782f90aca59bc2ef92951b8a16b446b84cf09ae387689191191d02405a2b2d2a710ca283c911881521863d8c3bd856490cb194c43292950b623872432c19924462b94329891900be265c4cc92850366219418890bb22de177a85dd0c308e921963a8874f0d3e151c2ef40758ca6246491d803d25365a9c17f87590a0642ec75285e1005e179494790390b5e4a647b184d5136601d443290c7a5720f5c8be4fab86ce250a432c865193744ac2258faa90cb21942508fa10896446a432c865193541d61339074a18724644c98814a177194c91d929b2d4e0bfc3ac82cd007a246412684171ec6099cb379295041640e494c88d72c3e42ea858c7510e9e19445e2446f808e11ba853c1b902ca26ea84ec0770135421e7ae904d89ae47ca81dd4a523e53a56a528e949aab2fe489348a9833209a43adca730495093e12788a8887b17442ca8d54849f421c3ad824f04ba10f4863429b92f20a6a818d3730101065e91a8196a02724648095025807a09a2121c249048615a42fa83c503893f7e2db873c9aeb18646ba4c418c32186c6204fd1a4ca32ba7a5c6d106c13cde06f868e9d63048c01f4e0b837205a495f483f907e382a042c5630abe0212740c0350b16466272dc15d25ed38fe54c868e991f170c6474e0789ce43126fac0a100ed36c644d81a92605368632f80e71be9270e0e986b306aa3682453c61913851dbe1aa876e911b0744033879d06aa4ebc98a41a78d661c4423c93e71106221444688a7034e4b8a6bac0af03a20d54acf87d1919621243e88875285a034a6b3c79b0f2a30ca6a7d15b244d34be20785e499d7548419c866f0af5325e68f91c29893264c6d74bf9a3463d725a7ce8b2a35084674082111ae92bb66b18e4d28ce111471f49b38d8a34ba44fc44b087e3ef2438cf651e95193e2d7840f2d2d15d637e864f0bc911be01491fe86e711b4050846e83eb1bd420b81f4865b) (ReplayFast.packedGroup 6 0x3c940a88e549c7f05ac0c94dd79692564a4b8c22723ed24ce05080c484f3186c13c487d92e21d5a0fdc58910fa21dc3fd88cf03f6183cae448c781ce197ca3a44f5887e13d232ec52d141d04fe09f91e5058d13d66ec8fce894b054451442f59bae14dc3a8874f1be604220ddc2f50b0a197425290f310fa21dc3fd88cf1266231a05fc1bb09e9006e00d80be8beb17d478745118a22396a132c3ab04c919ee365867a93ab146c7ab47d38fa638fa0f9c34103e50306060961682db05b48b3438382e20e0a2d4c9d50b5132860f78ca08a5348542944d3392323cea64fcc9f24bd259e1e18966951716446994a65aa422992110c1eb0441003e0078a8a82ab05547994d8f9232363a043c3c1010d1f263d387c889eb06b427a4aeb92322baa1dbd1d3076d3dae1ca920a915f24644574f5783aa4d42798cdb1278d26ee94484210e3e26ea0a1cdc7155202744f240b9828602e2069c1d9267a034a74ad40b2d1d382692996c30bf934b62068ce188b20dca635c26720dd052e4b8814a98cf41242258f56978b1e340e3868e95130b4457c4a6d8092515ca1345398c4e14e252cd4fd1c12118c3bd9646927b24f4536478782820cda316ca8914b1047e08f837a855b18b41564745a52a59bc81c45d7a3b22afa11fc23f0bae48ec13445d780721d1406f91af2526175c5d483368baf46c43a280df294a2f2c3c3891918ce0a74125816906fe175c5e24c678e8a1e1c11980df1796092c1408745235e4a4ca47833700ee10448d394a51e16319c2318e2918d64dc467088d7207531ae6ee92531789319e3a280df179610dc53d47878bf629ea11fc03901be2f2c94980770e8a469c62b829518ce08fc3c34c67a34e315c14f8465049205a45d4964f281a3c4262bcc6b053d1e1e92c8a7a8e8b1d1406f8d2d27251d1691d80a100ee2f2c9c983c50f0e0f0464381cd04d2092c2b085710d4a587437a8e948e7f1d1488591050e7e442238bd1cd1a15057e38b82a702bd313e9ea8b64823f0f040d681b902d2047a5f9d2cb28292c9e7d3819295732ae45938c6717e60e1c62b4b278e622c9c1ca83a1189d287650e92af1429175e2eb92529e1f0a049944e6d814239b45204efb9e1e0b7c77d483f8b161a4a244c489107d3bb6776825f04ba3dba782c17309313bb6851825b1ee93a2628c8d84821b0434a7d8aac821b0434a9c4e819d124cea736cb9f1f362e7205fc57b12f202fa734d687016654c271cc2b51ff938763298de38b263a926e2ce390e15368e34f85651ba5360e48c869f227135ce34f8d6d8f4a44ea6b0d2532d864b3a69ad04f1ebe0cf253ac4ab14e934be2f292a5013530ee206919e8b071034b5141b58b0607dc20481b497a71b1c97e4bb386ae59a25c5d20526452df620b868e960f164c58342bf83d207fc0fe8235057e48ca57ccf9908964402552c4e51c5129fe2c985af082639a24b9cf310816463a1d4c97307520e8c5ac4973955a0e7455948fb9f763e1c7668fed1f323f1c1b38da31b7d239e7cb8d951ea911e6980801911cd073648c81cd03e611e447d8a97224e14b43a787511a565624134859522ee066e0848843271a066a47dc1f323e522c6238835f086d11e60f991f303e611e490d805f123e4bf426d8467039a07744548435224d11e602f891f25fa135c26d84790f4e1de43ac951f039a246420688b109b206bc0df8143244622a46b6902512e522c623c87a700be07340f9891f25fa135c47d8471097648349dd88b114fe269c551d00721b6406a53fc1cd03e64c32458d21b14e64da450b9277007a031c45848fb80be247c97e84db09ae486c206919288f3017c48f92fd08f21d5438e872303e6073447d8aa314fe136a551d0d7293649fa53fc4d7081a561a525c40d09b523ee02f891f25fa07346c144798eaa1c7c90d81f3039a11e40ee88a90872449a454ca73251511e63aa871f2436547c0f981cd00be11e4454820921d2449a454c72303e607346d6930c88f3157c2cb8267224e10e423c8bcb1cda292a3bfd4a5013511e65be8d35087107ce0f981cd14790ab638f933883e707347ae81cd00be24643d286c70e0a1a740f987230e3e1d3c4b882890432066491d88a8851346bc1ed41f380be1e9436387050d2e1a7491082ad0786073448c810912ee25e44bf8f7b08f25b8c47d81f305124dbc3bf966901660054ae5477f866224645328269007a488a0f9c403078609341ed958d036e06bc0df922317521dfc01e956308e2032ca568e011e4a29fc17181f315f2112c7b848fbaace49ec0a083da88f313448c98f051fbd0ab602f96cd039a3d72112d3072499073602f8dd3044a0ab429681cd062211e447d88d7238647c4afd8aa291f747cc23cc2ad044a0734188874f0ea21a6c18681ff00be374c1668919049a1cc40bc84d723e2235c47d8479045242242bd826b0bd208dc5618aa520a60d9c1d9822d100a20da561d0bd08963de2552d0d908963e224cecb81261e2e2a47dc2251aa911e6156805f1ba6135c11281cd06221d3c3a8830d03fa07fc48c8479133a042436484b9046e040a23cc05f1ba6073426b84db044a0c340fe94a51232026c14e81dd25162b0c4cc41cd844a23ec0f88317055a1d443a7805f1ba614b40e6847904d22a0e69591269497026c14e447989ae235ca2d8a82839b0ab411288fb00be)) (q (ReplayFast.packedGroup 6 0xb342c2874109562e240168eb681cb04ec0128001009a0c1c18280e517d21d0478b8d9481cb04ec0268307010604ec000804d060e0c14166865f0b0a1d040c088cf0d2603947694181827601340128877089610fc7608e29154a13748798ec2827700040268025060e3cf478d81811df204ec6ca88930e861f5479a88771e4a38a455284dd21e63c9a0c0c307009a3cf401284ab00023c6c16687ff1d9504ee0be8eca81cb2a9479240b1806a12ac1ec408388963b32016c02d02fa3682000c04d05f24d6c17c830715f202c400080830b26100c0c087410aea04ec0728d010b5e178445780a113ed0606041804d05f2437c53f8b3282770004033808308060be41838593016215d457c8741027616bc1208d00827722bc5294001804a0be41838af90162020c1668341000204ec0c08a7f21bd06067088e130956009c2c283dd109e1ebc2df90dd00920f94a12861d0aae169cad683d90e721ccc99f413b804a0be41838af90956009c058858507ba213c00087af059a1d041ec8557027650942258f8c82770b3401282f9060e2be4058874121361b4c04180e38b2616bc20785e280030be4012800101c605f47c880e58482020a071c2f90162112c7c54001895e009401380b1010616fc17c830715f20b341a0800121be31b404140018b0a12ac8c180e500020f7442c87db23d220f43a0909b07b21acc9f3855b0cb6220c440882f11b22b4c37088530f3a095c1b883b08163020c2df82f9060e2be40268025059a0d048728f011c5638bc01390f914fe1c0453390eb0b1612ac1ee8049109e21643d787db01c60fa425780b1001a3e5c72090f10276112487e413b9c5a126c93286710415038e25585570b4e168cad683d90f221cd499f40b185f20d041668025060e2be404185bf21ca0134780802721f229fc53390eb0092471c12680b121fa21cc25580270b160f7442c87db23d2460c87880e3092a1eda058c4ab0b160f7442c883d109e1ebc3a181810276426c1ec8001076a155c32c879d2a1a0fa2041c2f9060e013401282cd010602c487f8f0121f22be42bf84ab11d2213c43b88590fb6215445681c921e21ebc20588bb04e2038c9328657270256b2138d18302f240dc37f84d68393009c074848b23d2572426e81790e6214d2058c2f90162112c7ca419f9a5a13d2058c2f9009a4d6c01282f9060e2be40588741059a102c84d86d3033e013418383050357345c047419f85f2067c2258f90833f02c417c830715f200942558027059a102c2c283dd10a21ecc3a08f3b0aae213c3d7909b0dae196432d80830a06172c31b863908ea11c4206844f1b7e386c70b88a5112a15245de40b185f20c1c57c804d004a0d0487290e31dfa102c05890df033e06ac2cf90dd081a570a0d5c67f0956102c01390e50b0a0f744278d0321663b64700419f859a12ac20580270b0a0f7442a88ad0d22155c30385c88163009402682f91dfa009c1838af921ca161487182cd0956102c1ee909b109e1b4c3d790df09b6103486e8da5284d020e17c808321ca111c870408385f20c1c57c80830e861d0487e408385f200941838af9060a020c87e81810892239a041c44708963e4a021c807033e072440b82e102b615e432f80e703ce12ac01a80b106de17bc3f680431036166c4a440438086020c3d640b18d6a0ef409a80e703ce00d44188833105e209c46d81ab1156343ca6580b10b3618e42f582710c4122ee25784b7284e43aa444c81705c121ce872817d1f2d155645d855490c312ac89f4819853a2064145481bad1a2384a65481984ce0a7a402c18102fa3fa2279c16509e621cc8d647ff82fa00b4073865f06ce3a3408e47b7a1da11047cb40538076014c8fd440982da22221ecc7b708490366204804914ed0096183830518ce036417c900f0cbe00940268edb1e82411c81186d3059a39c4115911d07b2410c25086ed0dfe40d46dc8e5505571394ac48478845715fc7a2402581b20c147aa82f9004a3b6472c4025860a20147a080d91ce23b6c012830718ce411c17c900f0cbe408c166900500fe09541b3836106320aac4ae881f10362064427886123761ffc212822b249e342cb5e8e5911de34b46df902a92bb205c8df8d0b12ba400463590049e8b1d0c2538f3a900b52944024f418482201606c830520790f66b5e911c81b3112c18282f91e8a20141838c6707b21d0406c82cd1e823d0c2f78b8906ce058c22382b7106e3d441d984e529653d0617c88051db338a4b27826724b13b462728530900b0c1472a4163900a205c32f816296eb58e43f643d9860a34a206cc30501b20f648108241203d0f6618280d9060e319c5ba83d9009a3b42694c44b1e910f666358fff0b0a34a404f8f4881b30984183830518ce0be406c865f1e890366182826105f23d145ba8c6b049a0c1c1828c6704c2161406c8ed90816182c7a087fd04d60f6472a4f3b8d264b444744ed9860a09847a982411e9d0366130824d060a036476c8e211d653b66182804d1db103665ba8c6b049a0c1c1828c670e82098417c82cd03d23acc7a0803b12a216842b0856301b2180e06f8bca81b3093464382492c9e180c15b94c3092612644b680d92459180e0f385850d26233c30187ec96eb0c145ba4d298056102c3058d2896eb2dd412b82611e853c3e1958f188f0b2b943c24e5ba24e) (q (ReplayFast.packedGroup 6 0x3a9c7568d3b1cc6102c74e8d551a7238b410a8d9f22ed0016080811b000a223c3299411082e577c2d78e9f08960f0c7268e75080e4ae2002c005023637241e18a3d0276046c044820d02c6047420b888e823b00bc08e946c82c7028404d85db00ed04ee002811b28b63722080c0050786352c6b4812d1aba040400083588203321c1338d5706ce02241e083c31286358a002c08907820f0c0f88101000a365c6b4812d1aba0b7c08d8d63061e0c6c56b8c4518860e1c1c58be300be313208ec6f5111d0406a088e9f0202046e120888e82030224030858f041a0f0c04d844b023604042c88e4d111e1bd420b85dd0b5e39d42038c8308dd046e12d8e62820302240f883c3078236b41068061013600dc080929d0882100c203888f16be51b432b969d0da6507473d8d2d1d0d04060f883c3078236b4044820d00c2026c2c783c507ae35fcadc40e3a8a6330a058c40d09aa10341b9845f1a5a12dc25f84bd07ea02c46da84db26ce1bd437880e329be210c48c84750e9e36742978ac50b2a5b1c0808ab91c01040631d877e81c74d9c26d8db5078a0f0c0d983c10f0238640e6944b0a0a50dc2fe96b914e6064a058d17f1c3d020e3a787510451010e2d88fc8805b0004094402582025a4a000c02d01ca164c0718043004a020c0138001009a0b342c584ab027602c4050811b118e019c4f7411b809a03942c9802d059a00940008083004e010c071813b0162028425580e7023a207c3ec889302360e8c03389ec823b010c071804d01ca164c01682cd004a000404180270276100c255858b01ce0b841cb811d0fb2234ca0a86d30bc616bc12094ba827712ac2c5831c8163100c2f085e50b5e1c04a5d402d81ca164c00080e30cbe010c0f38025059a16143a0802d0c6e04ec46780b1080617fc5ba413b859a000402180e30b0a1d0432f869301c612ac012402d81c6010c00082cd005a095c2f78163027500b616680250002020c071858500861d04072865f095602c441f802d080e233c40b8579063205ec380836082f73e048658fbe82ef028452740e58002038c02180250106013418382cd0f9603940bb817d01ce12ac8c187ff1bce102c6ec9449219d05de32f802701ce3fac255840b0456460c1ee820b02f6213c39d87e71111039600080e30cbe010c0268025059a1d0407281771bb602c2072c04301c61d04000804d004a0b3413880e50e82197c058819f1d7d09c602180e30e82000432f8083004a0b34105c40b016105de3a080e4827722dcb1a40e582fa3652071c043004a020c00080e7060e0b3407280e30276465c7f7817d0f96259420591830892128c8ca8ed12309038e071824102ed0726960925882ef05dc0728307060a066401280431fde05f4041800101ce0be416691970f96102c8c184a3230a07244b28aa509e64344a1a928506ce09544fc41c981ca0c1c7f7809f060e03940418fef060a06640658025059a465c205804302fa000407387cb2306128c8c28177068225942728deb1026119414f417781ca0c1c0718305033200940218fef02fa020c013800101ce0b34126813b232e1f2c20591830946461413390d106ce259469684e522ca14bc02487312cc220dc1d9413b8482038a072c2f902ee3b6407280e30086009400080e7009a0c1c166818104821f2c09d8d2d0896365c7c38fed1f8e0d9c2f7859f104254ac32b8fdb09ca5024b4885310a5e12e400c81790e6222c422788fa8303095c1308f8682ef0c1c4b240e581ca0c1c0718d2d12c904ee223817681cb04ec0ff8563060e03940268c090142038c0218025060a321c0d580e101b606043ac88050332268455484d104c22c5c72f8e6a83030c14183804d01ca038c0d5813b03fe1bfc60480a10682140c0c095d70c1632da09dc30701ca013460480e300860be418281ab06ae1bfc376813b0303119c4b28ced206e35cc6a0817788963fa209dc0e102763554942816b02ce4c044b2413b814207a44b28ed902760d94564931d051a05da09dd2ab076e2682072c0a11cf2038e1839191060e02662258fe28087010c183914f08963eea021c0430896010c0418001009a009416691450132201c306840701c502668a284490cbe039c0f38179013238040728d2d0e6244c420380b081cb452401391451a5a5acc29a9131227a137402487b521e5010e0218fb881c729fc8984043859a0094000813b0106038c072810f030235ac7d684070085060653f8fb281c704ec2c28001004a020c0138307060a0b340e480e30301072607386d30e024e545f9811a830324747d6413b804a12ac07281790002020c01282cd0276100c32f8027088e0f6402187310a6e398209dc001004a020c02682cd030204ec205819f2abd06062b6813b8cbe56b402186d309b63972021c5850cbe009c1ec8a752b5a1ce4399884f00862142072c0e50bde1614000865f004a020c0f382cd0956224c40387d50fb2100c20584070fda234c2cc94150da64ddc8a184f51a5a44ba072c0010cbe00940418027059a0d04255880725d2101c1de843f01ca37e472b94491ca503962c2865f004e079c2558d951126201c97487390e661f543eb87d90816180440b855d11a60b8435e9415267e1b842d288d9104a20b49d640838276020c026844b1d79023e05085e5011d020e09d80250002013418380e50106) (ReplayFast.packedGroup 6 0xd20fdc09d144500d66c08073006a36340ddc4172cbd00d60398d811b26111c6c380b11ae206ec689833510be21ec2c380351a8e07ec6bd82db09ae1cf48d88d5f05e31994076848c85b714fc3698b76837701cc6c08d93088e361c058843f1aee14ec20c936705e213546b2929707ae2a6a01ac1bb006a128c6bd8d8103f701cc3368d93087e35dcb4984e52812006429784b90ea217b201ac03503f6344c16d8d71084a364a151c3e3054510962c3843f1aee0bc4201841b07ba0f8c6c642f180e614f429d8d8106e633dc27584db08b610520fdc1fb1ae20b6e6c080b100e507ee29d8407066a1ebc6c0884f0546337420b8d8c80e701cc24a81bb9b26111c6c34073892a07ec6a38d81092a364c01a87b5095610fc6bb853d1a5a35c42128d8d082e201c6bd90f325da21e40dd840710ba353468983eb01be01cc6a941fb892a364c16d8d4d03f635ec40f843f1aed07ee01b84951b261ed4250848503f60bc46b542db892a205c6bd84951ad61ed4250848510ee233c43d8855092a364c2c287412b920b3417382db1aca357cb5380f51b1a23a46fb8d12902f125440f88171aed207e24a8d6b0a7a14ec2728aa52d56356433a8d5f06ce32aa40bc495087e364a24ac44b0929201e29e853b09ca33da1f5c5410a7e0faa24ace99092a39dc2208d2d1d05125624a88171d52201c2038d3d01be5a52403c0310f6a125422092ed1d063a3c403881b88923a82403c53d0a76201a40bc0310f6a125429e853b080a109422092ed094e3a0c7478ea1100f1394672449588963a6420b84951d511ffe48a9272892b201c3ff87b5088200c42258e831cee109425584a71b763a8407b84e5092a5a7c29785310976285a403c40d100b112c74c47ff88061ed401892ed08963a3a3f9c4e9072d1fb60708396884b101421283e3a3fa0f8a3dac7ed1d5d121e24380e90f691fb62258d98866b150429f8049080e0f92197c335065e026a3f5ca3d2cd23d72247c1dd09aa464c39e848f02d60e5a3f3cad917e2183c64047db99523174629838b18f50c160eb8f1282af019c0e8889911361f748d9815703520c12010c28d00411f66550965116210e1e010828d169500865cb8b31148e2ef40108bc30fb20e641c38b5f170e1c8c40a87bf17811f665de8a4703a602845df87d7263100865de8a4703a600823ebc849113a255a3dbc1db03a62a822cec59d06450d0e3db8a81068629c23eac7d507320e8463d47d598520e745f547d1959a0e7c57f47b7869e0d2462347b382121c842cd47ad8c12525a3c6c28d0d1d1e167768f588f03194c37b85e48ef34db42de887c8e873bd480882df13e11cee5d0930f17ad0aae0db849a800b00141554739800a3c3a17ac00505e9023e002808e8e6b0014a6f4539800a14e2399c00526411c5e0028f388e1b00146e2414b800a052a385c0050e1510f6002843c833700140cd46e1800a381a36bc0051ac111e600284788d9300143c246bf800a3f720fac00503e91af6002916a891300142444183800a060a05bc005016d1a560028e4881f3001407c4693800a4dca348c005128d0b0e00282c280b3001402c467f800a322a2f8c0050be119ce00287ea811700140454671800a319232dc00523bd196600290088caf00145894651800a3b82324c00519791886002917482ab00140aa4453800a114a28bc0050a2d18760028f328c03001446f45f7800a1a522f6c005260117ae00285f68bbb001496645cb800a397a2e4c00525b9169e00292bc8b4b001494345a3800a39122cdc0052621166600292ea8b1f00149584579800a4b3a2bac0052189157600286c88ab700147904557800a3a6a2a3c0051c7915160028e3489e7001478c44bd800a34fa001c0050005126e00289748917001449b446f800a243222ac0050c911056002884287ff00143f943f5800a1e321f4c00508a90f66002870c87a3001435f43c5800a19421e1c0050a8d0f060028544876f001420a43b3800a23d21afc00506bd071e00281c6838b00140e241bd800a06f2079c00501e5042600281088103001404043b1800a399a110cd5b04410e5e002903086e349a4652838719810dbe00281ed16990d96150831d8cfa04140d9431b975e1efc5214315a4ca0014a8e8672860f0014385824a860b07449a442f983ae186405787d112350b6616c82db18cd0b86ada8bb10a3e2eaa138c0051789096e00281b904fe4a8a115d59b0b8e3bc210ac69b0d4615ea108c00d0576476a105c3ff0ade008a0f3c45907a106ce18a80010621067e0009308830334a4811417b81421d1446b416388b60dca09dc0e71a2104b60c090d104aa3fba08eca7d074628a208dc5a10e2d044e314928c8203291c51281131475039625b8d2d016236a497e8e1880ff01fc53640898d6a1b7a023c047005616042d0840b202900166438101000a0f041e2811b1ade022407294068113099c08e826722ee112c7318e031c5a0d9c04483c10786250a08ec08907820f0c6b48d5d1aae3eac6b1411b823609a2080c24d000a0224080812d0276352c01b811c82771de43c087550782099c6b48d5d1b22365ca1c8d56823b35a46c58d5d1b22365c13482f10b42197c11385ed1a4104061e083c50202046ea32821082030014080844b009a4454a2d8e4c8203001422582690ef21e043aa80890782)))) (q (q (ReplayFast.packedGroup 6 0x1554b1a4325842e300a182c7051b520b46363908885771e74182426f8c9a0422121c109133617b202bc2d104de015a117c69d0d2e25e475141ef96ca07bc5b1824304f62dac28f822e848707bc5b18b6516ce2cfc4988aad0a42248c44a889b245e22fc1218b6b0e421e945ac930d1eee05c44b08341147a16fc2e191f717a6089c4c38b5c84872d9c5b28b3f0c362ff455641ef96ce2d9426e850704860aec5b5871103dd0aee3d28f7702e21c8c574424396ca2d9c3cf85070a92226c45f8b3f0c3608bc5b58039138a16fc48f92fd06824c32117cb67167e186c1e941ef8c0e2ab41d496e482e3369c0b88ab3071e2e020b8c39b156103f617e836305fa19bc34e86e701fa08bc0b8800d041209a20b8c2fd045e19bc34e86e70df21e940f780b30e460e048fb810902e225fc6e18fca845f0bf4337869d0dce03f41ac8325051a00e403c87a5009a07bc13385dd0af600fc11780b30e46260c2379556845f006415d824a81fb1e940f780fd064a0a540cd80bb0b860a2c391955b048503f616380fd003217c2001c0df083a038406d8467000608bc04043ffacba1a3a1f5ca35145a0d4451443e98b220f0c2f042c58452489a14cc0390cde0a642b086a30b2a0b1490382c9150e00641f481cd049210e45fb8a63224d0fa614c86a300720d8a162c16926de0a6435180390cde0b140e68aed053e0a5413e809b22c248b41634299807219bc14c87a707d6379435583e926de0ac469595f087d300e433782990f4e0fac0f789770e9e04246f2826d04460fa416581cd0f4e1d3c08486d115ca00e414a828b1a5621921f4c00d002a01bc04d4223866616e4111801507d10fae9b583c1a91e066214dd1b51af10a6601c866f05321aaa069c0ad01a50a6617e81cd053d096e1fb83f306e5069e48c8976833709ac47e8978832b002c0ca413f850254ea01cc6970d3a1a7c3d28919034e1c8c9b780390df21b9437a819b039a1a844bc8ccb053229cc0ee86c880731e9491081a72776283c34f8697027e4dbc39189190d3a096c8d891d1280a3a8c4be8039130e17d47f3837284b7069c34b81690e46246434e928504b6151c4c3897708e1096e0d38169250a1e9434f869726d64dbc39189190d3a073414d96cb1a0a26320d3c1a7039a0fac12d868e85371b8c1e0829b0d21096e1ff83eb034e1e9434f825b244606640e685032442500c91696c501661facb38824517fd0ffe1f581a701be073434743eb834e1e9434f869d0d2e096c0cc874f039a246462a819a84b748ec12d87a524420fac34f8a730f4a17b453d43eb8d3a246412d83eb0d3e29cc1218bf7034e1e9491086970a061d3c2f68109130e25e44c98be084b70faca4787a52442246434e869f0ef61e0c362898d26da1b1c0c78191280a0ffc0df825b2d3e17f21f5c1a7039908861ac82191c85069e34f869d034e081437c87a524420de414a86f90dee1b9c48c86970d3a1a7c3d28979021207143a7871f033246bc8d3948f280a29cca0684cb0486244c1458221289e46f47968a5d182a304c5fd8c191f9a305a0d3c6e712321a5c34e869f0f4a0fac4bc8109038a0d643a78219034d0fae34f83eb247629cc13485dd04950fae37c86f70dce246434b869d0d3e066457292230e9e151c4c3897708e2077406f835906e6483c7f392c50c020cfa0d3c199235e523c19f4035806a069a1f1c0350f790eb601a87e0866b00d445242f193a2476a16dcda90af10a8e79584a91da907ee3828da90d8e4d2a076c591078a15ea03fc5910b5e3542039c52d0e422c8a024c6f51a5d00d603980490a7a14ec01a82f080e714f429d804919ed00d629e853b00e6012458d854119e600d423381fa809300d4024844b00fe36ec0be8e64809301cc2a0853b161601244f1846701d9012601a853b00e6112c2a08b0b124a14fc58c83e300fe00c40658097066a11d416d840307da13946dd8e8f1cee487c24382a300923aa420d8d3c866b01cc29d85411616119407641f589720422076cb0507ae2c42039c07f033203b419a83ad0a5a01fc01a80730a7611042258e831b7611642728e77243e33742028ea903ea3a621d6c53d0a7633941eb8cf6866b03b403f803500e614f429f853b066a33fc22582db1b76116c7148e050a5e4dbc3a7875119ee32ac0848e65243e12e41b38e24866b0b6c29680ed08ca100c281803508b21394225807f00e619f43b587670ec214ec6dd8e77243e0a8c67c863f19f503b603f80350a8214f429d8cf305b6112c1f184e519de487c6dd407f806a01fc07642f187ae339216dc03501db11042258e8280ff01fc1f140b18e7a30ec8f2407f80e601fc22c83ad05b600d42258e771d1e38bc178887910ba0cd41f58d3d289e37b203fc073075a0b6c01a80310a8214fc29d91d501620dcc4d5844b1d32106420b8e771d1e38bc7028ea91a7a03b403f40b180e602c4402803485b700d4039853d0a7e14ec8d88303291e0b6c1f183ad23a2002cb528425090a116c22c84670e7a33fc510844b013a2c642968e99082a1aa2242c3bf086e47549ab442586e601cc1d6853f0a76116439e8ce287c700d4225881a85b70b6c039948f060619bc8d88ba90012002c01c83e30d8e109435687230f4a3a8c2d1845b086d109603985911d52102c69e43e388060c0c33793850ba25a5c6f342db8896) (ReplayFast.packedGroup 6 0x550caf686cf0d96240a412c299157e20944178bdb05322afc41988a1124520ce4258e37174120c65e08b8f05322afc52892b3174120be39d80a10f4e0a6455f895514a22e845e092b3030e2e3c5b484210e4625a435183cf11ae57b411d8ef6879f1e8c94f88a110960f3a39dc299157e2cec290827517410a665d0827316760a645ef83a1105d092614082490e3e0422139c73b17be2e841398b69073a20be957851b178109ce139882f053a27d45d0873b17be2f0428d8e6f27aa5b4440d88d6905f2e840ed827317b61cec5ef828d152a2d42139c0a113ea076439d8bdf125a22549178ba1105e0a3c4768a4916a25b441ce80ad16d2235c85082b1041a09cca1a473b80361cea14ccba1167620c414f8c9105322e3a418c0a100ba1cea039c073053d20be1a08ba12c1a2f02412c51d178114ae5288abf17422f7c5ed83a303a614ac30392c926552086b188b5a8c8f38c41d1937f0c8d207e1d581cf0a4618243d687652dc9206e0b482b111ed205eab795432bda1b3c4814299a776028414c8420900f0ba41718180900b04e496147f59c5209a23f0ca35069e2c023e8c55f0ad2086481c4405880a2e023e7c32b01011f0635387bd846609a22e9c6c30ba64c9a3dac0df24591ebe24f8c0a8eff157c2b586c324851cce03c81dd0e651dae67493d519751d9e31486250c4e473caa7440189a20d8a1fec3fd09a210023b0c6c7056242844ed828d0086494a3aac0a116f62d2451e88d706823d9451989ad1ba634da39ac6c713110c7e3ca82cd063e0f540ab431f859a0f5418f962316550c7e18f8c0d014227ea18fd4f3063d055e0ab93e8863f27f40508c26834325b4011831f07ee068423145fba3aa17ec229472580024862388d6c311ad1c1e58786a88a7714ec56644138b5e104a37ac1af037e46bc38b46c9856a06ca362c3db14791aae54781808d2331c44908c7c8ce701e4547832e8ccb0304297465d8c0e4bd436c89408c7f1dcc3bd878327820f4215fc217057d0b9e17382e518cd18b66d487290e4a24ba2f8c1fd2c51104e209949e8bc73bec77145dd806e31622e8cae30b7301e40c045abaaba346a1e1c7cf0785161637d86e9048515ee25793708aab0fd42f140ff81fe541a2a0c73d1a6114fe1958e428a7b5b7c5ec85251779078e0f1939a8a771f448284507a5aa0d8a279c2eb151111be1e1846f083913766cd920889973a04935933a896f2934523960d1481123e279816b0ce50cce5298607149d0cbe80c844b1e8d03b637185a301d900c6018802b006e3ad2155cc2114be0d54603406f86821dfc03782ab0e4e066491183410ca6246400d863b06660cbc0ff8301056a25dc8b88655021213642739342865f0d047ae917322e10aae03783410ca60aac90c809b06663d749c5917085570d043bf829500de0bfc15a80a124f20ccc10c834100360aac7008e5b0c590aae14a862912320aac2bd86550b450aae0cc801b0caa042427587c080df01bc1a091f10ca6123c911803d28de06bc05082ab065e45c426b448f868247c425b406f868247c4247806f028212deb3484d6891f0d0401e81fd24461faa037c267014201bc14783410036026c24792270ef61f3c19d8a6509d646ba247c28f01361954162445594a60d545d141f38f46477200dc3410036017448c848f03e611543638a3c83e70d0400d803903e51286250891f25f9128648c9138891f360c6e943c1826e538202ec01b068200e402e81f39b522f4c40a8a3c80bb01741a081f3053e037c5be405d803600e41a0805d07821c2202ec4a103ba006c01c87a5068207cc06f82950d1e4a3c05d8d450eb21d54a8f86e109aa12dc6f184cb091e3f7c0a28459142e0172265c3410cee28f225bc01b00720d040f98e4322c22c9c51e96630ced12860f9829e878300e43d28e7c866300e43ac401b9eba246446b834103e60cc48f884d707820ce43c383370d9e1b2c3fa9223221a006c14a43c183e6132a198c34111ae07cc1e0865d096e128419884dc89f71d3c3a8810889bb1364265d18b2b7d12860f988d7068212dc19e922305fe0d048b084d7094112de0f988d70da2247c26b830109430de4adf43c18eb24db4aa191af07820cea139c22704e5125606f81c0891b34241d388c31d21121e119829e890b313c5ac44819c421a3a21ccda90b8508a611491a4884b2eac9578b92880b28fc1a48b6c84e355244e240bd8b560284aef8271080a17d482a80bd01be17e43474405a87602f613880bd08b63f2a138c37308b6036c0708270872f12ec26a4271814212043be802f2a3e29ec70f83971c3108462cd8a7a817b0284146905c80bb1b1c05e82110012004c02e898923b6415c0508ea50b22378c0178271052a349418b82c884e3038407142118142084401f8de32bc24584a0f97168423028436382110eea1df42d5863307d2489c70a87068423028494786c72a425c5c13885af283e03b44e3916123e2051425b932304d60e1c4d782f518e61cd205ec0bd01424a3c01786c7001a006400a8777042226244bd91db035a07749038ea5264616443198271021213ec89d872e84e3028436387710eea1bec13883732e2e16bc2f08593007e101402ec01300b91016a0f828d2cd50f4e592860b16cd0ea6b2b866d29b50e3e5d8839d17250436050909c8203043408043818e82)) (q (ReplayFast.packedGroup 6 0x265a002c077123e0d041b9852d0a06193448c81af0362064426a83cb2472000400284591e4a0f3c72a8485022212da002c00508c50f2e2af85591c1a11e4231435f9232194c01c87a506e60d7c2af85690d864aec1e581af052a13542ac9057000b001426743cb9232194c01c87a51a8a0dcc24d835f0abe15a495d80770c9a0d0428183cb11c616ec34a8193247a2fdc1fd95d68797246401c855f0ad24aec2ac87cc86bf0a543d2864d06e6155c08489190ca600e46a2849b0e0601dc0e2835f018e114c0c883cb051609240058597000221a21e5c3410a0609f46d981b3079621a400596a50c39114e1b980770c9a15742e891a5220e114c30ecf2525ae0f3a2e8c0552972114a2aec0c71e12382ca4f80808aaf00e448f449b80721282243c48720c90f3e5d389ef00ce291a1c0d3d51575095685b82551f2d0dae0dc81b109350c7e5ad8ca3174d061e59b8a37164a2cf418f8b2c82ef061c5df817716ce293c5ea89d51142212c9e28b9e82ef0dac0bb829e86d72efc0c38bd506d64b845cf436b87022af40c38177173e0e2c5c6836b10360a721b5c187173e2efc5bd836b17a90e065278bbf030e05dc5cf8381171a191c0ae8bd11bbe0a721c0c187149e2efc2ae8b9e830f2e7c5ee8187157a293c1c08b67073617421c0cb9f17ba061c55e8a4f177e05dc5ea92b3256e0f3c5c68b3906821b2c5bd418797aa006c9878b9e82ef2e7c5df8bd502ee4c3c1a78b6722c62dec0c3838100ba2f7429788ff0c390e0655e85310a6e4acc8468b8c830f2efc2ab8bd512ae226444a8885111618945e484d508ce061c55e9655246a29ea0c3c177026e1e8c0c392b307024b9c5b38b8d17a223fc5bd46258aae2efc26883d7175918766918b8c8abb056c323455797aa15742ab91f28abb05dc1a0834f16f62d9c363895f17ba157428d8bbe8abb15748f992af069e2dec1c58b670ec22e322aecf370aaf0d049878bd48a87287c4eb8355142914ee0048013042e262215ec571057a092a189ccb9062514ce04083b71e09149e16688f085234abc96d8cc12e0633620fac29103e914467a584d68a1b1e242ae84d687930a741ad829e85db1c4c1e442d38e860b4c17582ec8987130c4d344e3944e2d2a039c4e30a7a01cc00d934680e7138c29e85030a3214345e789290e4201cc0e6921b2b52141c18481988a0b2e744468a4c89c73bcc27185271779138e7798aba88ab2ad421243938a622aa459b850316564abc9ea838909ba0f54594908d21310e06288876307810c8e1af87230a86189428242b98e9e14ca139c46901be09cc347836300021a3c1a08379215109ce233828d1bfa09cc1a083632d9e0bec000826924de25ac29493470d0a3142139c28d014247cc7839163238609cc5a484550c0e3a22157c8d706c247ca141c6c51eb9095eb378ccc845b2004763844b1e6905861338316827722e4191412d8ada3ba417181c081cf4e9c8f9401580020b3404d906f002a04b42ca943f060248ec004800d0276039c135829482771a7c29486db014224644c2906f25561e9c166840b0b0205843909221164604242ab85030da23d7c618820f1972107c46895610276226c29d8393236632c49f5822d13c905862c0840b059a5b1409d81611eaa3e947ec41618b02102c116843f088e058209dcf8b03024a0409d422d859a095c3a28fa51efd058605089e5166a2ca40b0871b166e0764271412d802a1e9c000809b20de0b342df86371ba61d6494489b5045a1c7414185290db204b42058b2d12ca1194b4d42839d963b3475b86d90bde095c1c090d3095649dc759422d8b7e277c29440158002026c83782cd052a09ac00a8595287e0c0491d800d01ce08b40c081510b7e102c2c095d51f62511c65c866d2ca619ac8f892b8845b132c15c94350432366c84c40e79d963af475b8eb91d6617bc12b836701ce111c21f822d1d8e3b044049693103a0abc761401580020a5404d82830c5241bc16685bf0c6e1dcc36c80151d963af475b87410bde095c1c08c3321a612ac3d4907f0cb23aca00ac6d90b7e026c31b85290f521c1483f8da90b861b0c16d94b902b23afc2e788b310ae005447484a70c3a196432b8fd68ee73b347dd812d08162cac59e8b2d09960e8c4b2846514262aa230ec61d056d1d167aa825d04ae3cfc7a18951000231ac04d473987360e64554472b8e56324a111c77304451b3e0db87388d7f1dc4367464b836e1afa261c2e7154502462d18090817f06e405f40fb81f6130a2b7c56f0fa10176050805c890300b424045f58c9617d207cc1b901f11a4e0df86928e770c24a144555882e1552370c91917d9016602c91da8acf246498e450f81be37ea21ec5670e8900d6287803483d307a421e4491991e04220b7c16f09211a560dc86948d9f1df437046bf82ce429a338c34117f10afe00082be89ef1afc94243b18b4613da15cc91905710dc633883b0835b0dc461140f9835a03e2349c1af0d2512a67ae88d705620cda176c2d505da3fc2169cc6715f20b4c3a1449d8952410424e9032895312a48c044c389863b94b0445258c0e1494295d2c92bc914a65eb873b05331b3c29482990fae27d4050852a8faf2d442948bdf05323f8455f46cf8a520a64147852a8a53209459d8ba1105e0a6455f81cf10621b3c3eb85288d9f0d047ae88d70d97) (q (ReplayFast.packedGroup 6 0x12fc0a2822b0a5e006c01c87a504ae097413682032cc639f2136d51f1a8a2fdc92c971684bb028459c8a5b07c21eba12bc1dd039a0a3402f83592a3e1b3c37080012a5108ae32484d5028a12fc06f83971232136c2818a5908b613ac216854507ea196c51e81c12b69084e206821308c20dca109c40d09aa12fc324837308b229ea0a9c06702a5049e09391cb24ba135a0e2c2bd20060b220dfc1d30a5506ee0508176827b27b45aa8b9281d7363c8fb816d2b9e4e22073ca53073a28ea06bc6a50ea21d3c35e40b3958e204c11580b3181502668f994bf01ce1b6404c40b3ab32452c563407f9eda112c84f406d8806445c6708f6880d32d7c523834f172d012e7f28820809301e41af4037869e0d14573402998fe0fac1a987e0804b06fc2018f0b0092194c03f8591252a07240dd91f30166035c6a180eb214a00a483e904b2122161c01b82570cd23fe48df82e52baa012c21f908b00da00948424037a09609b4830806d059e554c4d4857b211500a60df840303763c2c0e491f30ca61644024929500fe350c0758029214a04f43fc87c700d2032c01b940e81d73cbc2258ec4806f3c2c0dd81c90b220124329929523e6035c03f8d4304d607147978eef1dce3c7401b825d0b1203aa0e2c1bb0b2201243299295038a42bc2258f72838b16440248653252a01fc0dd90a504d63c2c0e491f301ae06fc2018d43038a095c8df82131cfe154c83e900d204d095e8f987c30fe204f4334802b00d507162c88049037607248f9826d038904f61718df081af01241608f5c816706ec0599145088e4502059c1bb039247cc0df84030092194c03f8591252a16fc12b801b016628cc7ae90a101ae28ac79488870a3a4e1c8609155215a186c1f340b384ae4db40dd81c923e616440248653252a0a1c5358339067a04f40594287837e095c0dd81c923e6006c2018f0b0092194c03f8591252a0a8c160828706060712160c30103890a1e8f9830d06960a1a151cb9723722c5212bc5910376072402482a323e6095c0e242a3837607242c8804923e61c1c024881103890a1e4ec96b5054640bc2c490a520190a16303851f25e5071632980490392164421e88d6837f0124b4c41b98f3e186c322875f21810126329804881835514087811115c101de92a8ce680930724024829d01be155c02480c1123201dc37186ef147a1a7c34c874706de168c0dc829d168e09a2060c0c100920a7406f80770dde06ec2c885e107d216bc0df872109624ae469b94bb0c0e05da0dfc6ef039206ec1e1869f050503063778591018217841f487232d0e1bbc06083e9009206ec0df837524e23f2a0dfc59101821784024829d01be06e40df840903fa09a20dfc59101821bbc68e804900ee06e417e826881832464024829d00ee06e42c885d51f3e0b040de80c10cde55941b7830104d103061be84670be901de02481b90dc61bbc0e4952100ee1754a98866f06de24bc060829d08ce06fc9cb81b707b62e2c13441bf8b92327c09e833c837307240dd83fe8183012437181c900ee1754a9883010cde0dbc134829480ef0724377859125e2347475285e107d24a3c017958d0b5e01dc180869f05620c0c397803f0e6a030423640778392164475285e12b1a1bbc1f48a8b0e465a1a024c6e3039206ec2c88049037201dc9788ea50d1e1e34ac6833d037e2064145823504662624a47803e8373066c14284f081db031c9a9407780923c2c2ea8077039206ec34780ed04d623f42c8866f06de24bc0cd82690e562692076c1c903761a3c2ea80770b221b8c13588fd038a1bbc19c9669050a122c82783c50be209a203bc26b11fa1b8c37781c90b2203b42d1828519d5012678581bb039201243478077050a122c1344077809201dc13f81bb039209a43474077839206ec03b81b9050728f48f941b984d623f434c874706de240203bc1c903764bc43c6847480931bbc0e481bb0b2248ec3e98267051a01dc14395e11d4a178440c85af037206fc57282fd06f6012495c82830d3e3a7465640498392012217ec301137d0a1e0dd87d304ce48ec0e4855905fa06fc14391f304d623f42ea8591037a266c37783c50dc606ec3e981c905060c040fe81030926103c1d4455984d623f42ea86ef050a03b40dd8fca896307240dd91f285fb09ac47e81c903761644145890103361d1c337867123e501de13588fd00ee0534a01803b245a4e643a34257860612c20e2c697033607120e4c6f70aba1e040dd825708ce36ac12b86f70b220284a8d92950ab206ec72181c91f95095e3298c6f06120bf448c86f70b224a542ef951b0b5a01341b0829d053e095c0df828b046a00fc87d455d80020d8a2acc0fd154d155e024841723e501268f98591009103de7e88caf01ee33d21e4c3c90b2615842ab93230026092c13445578b260d6a1e4c4210eb2164c02f83c9051a038446480e2899f24644c781bc896f1484a30415383b251fc6d881528937147c8db44798f2a147c9db44538eba1d9432243f785f6145a1e7c6ff0f550f2e61b930f18790d7e343810118cd08061c6872315a106c601c805f2d5d064e23a800580721d6401c87a50c9a2464329849b06be0a3c944871f0e3a4b4c0028039123e0dcc29687a509aa06c434a819324ee133c39e86cf06b2159c00096c68363156423083f7097e22bc91c80810402) (ReplayFast.packedGroup 6 0x144426c403380660af4050817700b6037c07581dd00662664020928502d64a2c91192df051a0934065800103ce1fd4aae935905463c94a569519059e15147e540a5968a391c5ca407b9a6e0e2c202405b8066017c6fe4033851a00cc02d807b039a045203dc2fb03ce01d69388e0080b7017c01980a102ee016c20b8e0f0c0e451202dc0db03ba016c1f48473016d016e02d80a10bca037c012803300f602dc8d78503084a09a45838cac80b7028494780df0066036c0ee828d25063254040850307d21094656805b0c9e3802019c1051232037c07580db03ba0a3405080b5006616fc01285e500be029403a925b08e6140c03d8227047225bc0bb88712b2a06e451c82fc80f7079c4b193c080eb029405a80a100664a3c02f8025017a0a341268179059a032c05b80e304ce51941258f8f00f65c6407d80752481038e0508033016a4a3c05b81dd051a06dc07180a51232079c134859305fe40e486391f2816f028494780df01d6077414684f7060e192caef8268814b02d40508033251e00bc02f85e5017a036c0ee83e907ea13dc2398a84806702d406d81dd051a02dc0a5803309b60fa46f986ff09ee11cc2d5403382960bec1a080df016e06b413380b5123203ac06d81dd051a05e416680cb014a2eec1b081830342140c32d807b2b6a38ec0198dda814b0d0406f81ad04ce03ac06d81dd12720a341268179059a032c0ba864904ee38ec7968ddb00b6029403d820a82eb07740ba414b816e0774146814b02eb496ca328a7a8297037c05b80b502ea246407580db0c9207b411c910d12de016c796814a83db0a34a328fca83432bac12d901282eb037c133891901d6036c0ee8939051a0fa426a84f708e61c2c0b5946517ea06841b940b7816a246406f80eb03ba24e414681e7039a05d426d83e909aa13dc05b899704d20bfc5d9825b02ce24644d9901323ea03fa0f3c00104d105d605a826901be0004185870923e63c1c8e195f5053231443428972816b02d4206840f02ea09a4000830b039a1c241394175816a10342338dd0816b119c0ba8269016a105c6e84175816a017c2df8467051a099c17f94351fa614f40508177169209c205ac0df01d6077449c828d0142107405a84d702ea000413382ff039a0faca1a91f10f5602dc247901282eb037c20e84d71232036c0ee826902ea496c11c865a82eb119c0ee80df051a09a48ea841d09ae03ac49c817507d602dc53d417589ae07741b08541028a13dc183857101fd03ae0fe8eb0816b037c05a81b1083a0f7c14680a102ee119c5a48919132a37f429e812303ce096c8868175123208e407541e78a7a37f40ee828d014205dc2338b4902ea496c9a08a130a5e499c998417582ee3f4c4a585491b0a3f2c44a8607083e21bc2288bb8816b1b4c126840d011613440ba8dfd00e606b405a417581b60774045925b25b211cc1f4852f08ce13440ba4115814205dc06f8e0f0c0e0e5c233860d02290366039808b0a6e03620acc1e714f50366045815901b20f5c22a40d98116119c06c84dd08590366268840d08ce022c0ac80e101b61b4c126828d01b2000454b87550d8e1ddc71c926503d9036626980df045a032c16080311f820364225915e83db29ec0fe8717135e1bc41fc81eb9d3a3ed20accbbd156e4abc5cb414ba57209da045c1591d56052c3c480e103d60a346e989190002521c37685450b4a09a438f8723060e12fc04541eb81c20564755814b0f4a1e2434f80a103d61dec6d487230002521c721829503da09242d2870b097e1c320f5c7890f4a1a7c48f810882b3052c3d287890d3e105c38083f50e46036c07081591c2a0ffa0acc0e101b6105c18884d482970564380869f03d61e241fa80a10b62052c1e4871f082e378c80e82510036094a128c3f50e4214c43ac415982b213447558dd301c21e2400085450e3e1c84391825111e60a34045826884a309348378bf682b3038475587a50d3e037c0ac84d51cfa19441a08001051a09f413b8251215110b60508177244a182c1cb4409a12a112c7b343ff8cee1884b3181b286231e2448f81090e461c8402f831122c259048c943118cee18840fe871706210da61b48467072d0da62338da306d20ffc1d083bb17b10ffe1b484671cd90eee05081db074205dcb818bb886d3093449942bd839a37f205ac0b5037506b6ab1830b0f9502d623380df019602d41b481ad1e3644c415e914c835b06b430c8d8520c50da6233828d072e39b47e981db1bad02d623380a10c0e24cc1468bb91c1e0ccc7e98bc317222f345a9857712960eec05a889522ae48bc1b4936287d713440a28123025e1bd446b850308ce041489391d5048e0fac050887087d7119c05095e9261e296c5498a8d039a186417e8d8487d3048c06d837304561bd21f0c0bd13610f0e2db814518be02021d4cb612e0630e21cbc0a102ee39b49898a4d176a074cafb437d974629045ce8b95165601cc0ea86190f590dbe59e825780e64f54526825717690d7e5229365265d0d4e1aa878a867b392c63440b381420de405980a104d20a34659927115dd0bf60bb86071f0a4f545d142e38fe61262167c5c70a510b067c780252ac50af601580d8854713d4a604287ab625aec12f909284db443c847425dab7e2a5a0a3cd0d028d095e0e988a6816702cc59c422b820a192426d84d5025e))))) (q (q (q (ReplayFast.packedGroup 6 0x135c35187890e9e1d44298850d021215a42fe86d1097203e4562408b80ae010402d869b0d3e1a8c3c480331232022ca2584d708ce023c186826923aa02e43a787510a621434084816f04761b4416540b98082016c045944b08ce023c13491d514f5023e047805b00821a7c04584d72d5202ec3a78751051a4222047c04100b61a7c04584d72896103406f80b90082016c48c808b2896103434f84d7014227043c486cd042a1a8c0fe830108ce015c01980df011e010402d869f0116135cb5480bb8082016c34f823c811f0fc43a885310cfe05cc26084b90a02596c57b408b8082015c02d869b0d3e1a8c06f80a101160c0404785e523e60abc8b195f5238647c41678f2d23de461c3c380d6811f016c045830100821a7c06f8467011e1074b2084c5055d023e012805a81171abc020805b0d3e02842f28c4880af010402d869f01be028418483030616022c126808f017617948f982af22c657d418c91f1059e38ec9b8918d21ee015c8bd40bb811e022c02d830b0606119c134828d24de3f2a047c08b0082016c184830b06061a7ca2584d708ce47c446b8269051a49bc893408b8082016c184830b06061a7c06f868f09ae47c46e588d7048901de8939259048d016e02d808b048201dc7e5408b80b6022c04780770082016c0008f8f0066100c6b682cd01be028406594ad1e4a56e46e58bf711823bb2047c0410066028404780bb1ae6179205dc08f00b6022e0208077123e0d0405a808b153902d605084db02fd023e02d8041051a000413480770eb200cc06f8d6d0a620d84846808f03560bec68691c9049615a491392491256143a047c4171f9501de020803300ee33846b9803300b628cc000834101be45a41b0808f1a320bec05940778082016c3ac80010066119c6b691d5077e0d8413480410f12028406d80e10f9e390a02dc041006602d405d81fd0eb2016c06d80e1224e14c401984e50e2e4ad202dc041018a1d642818467016a02ec0ff805b006628cc48c88d700ee105c207817b1bde0bfc64b40778142458c783854f112a21bc03b80d912ca1b6429440d9883e0a34294835306bd01de2a7889510de0a8c20f828d19ce01dc1a98c40818b016c06f80a10bca03148f9916311ae57d479682cf0b6e116415140c580b6136a05dc04101be1a3c04584db0066010448f80b501be1a3c045840d0eb202ec0d984670a62372c06284e90cf2036c3f640c589ae103426c873d163e235c8ea8246817700f409340b58082037c05080b50d1e022c26b8dcb048a2fdc46b80b79182458205ac30f062e03d4020891f00b6038414680b509b61d64134804100660dcc7e5845928ca2a942fd8817098e051a05ac0e101b6016c020891f0066119c3ac826923aa3f2c29884d7163e020427484d880b701040458f62808300cc05a805b037601041468ac114662a5455540b5816a16fc06240b581762e8c01980b71d3a02d205bc0b70066036405d8ba300b601048fc83410ec234da062c0bb006628cc0dd805b00820a3490e8b528177016c291971b03760104303828d00b600cc5199179037502de02d81bb008200cc14c80b7174628cc05d8b930c7a186c1468b44817700cc020805b037602dc14c8ba3156602ec0628a412902225444585231466119c5ca86190a2619745cd88ff1d39031614c8a412902225c45e8ab30a4603143b18b970c0e052a062ca330a9a2e5a05dca412902226446d852311ae2dbc41586b529ee0a8418e86de816f3144020805b053200cc05b83a30f7e289205bc04100b60a6401994232666289205ac05b00663504957405b973a2f640198abb074606ec51980a11f0a00cc6a0852a808302840bb80410066210451980a1185a2e745ec8e270a55010605b80b5006602845198071103e0eac9d5852300b6225c13a8c9d101e0104899826512e2333a038c071156502de01984dd158224245d140b5967a00cc55493ab1142212c7188b2a80b7243c9d588970fc6148c27f82591069010605082dc806702840198041018a010401980a102ee02dc05a878904d602ec02d8001068200cc0ee808b04f61e9434f8575070e0a1c85440b78c16372a020c033052a02dc06d805b03ba09ac07f87590a5a0e1c0208649022a56c49dc86bf028a20541b0411581165772020c26b00b602dc07f83870eb214b400081dd279e488cb5e8293008103fe05b826b00b60c2434d9223250a03fc1c3804113b102de05b81dd00b6496c96c82fb1ca102de02d8341006602840bb84cb25ca267476480731ed62e740df8a4c80b7016c02e8033126602da07dc40d097e135205bc033016e0a52075c0a102ee26e41c340b7816e04540ea80fb0a06036c02d805d0066077406f80a10f1a03ac0bb92d908e6564cb8183e90eca119c1488b2f07760df208ac0b701b6016c02e803303ba037c05a878d022a2cdc78392d908e60da41f4414b8d0a187a07dc05b016e00cc02e81dd24b603ec08ac0a102ee132c5ce8bd903a614f429540fb83ba496c05b805b00ba00cc0ea80eb814205dc26595931c1e038e3b29044816f00cc02d805d146e29348908f7c80b7016c019933680b700cc0ee80df0142016c06d80b50f1a0a0413e8417065a05dc8548277251e022c70592e5010218242098f68816b00cc14a405b8066037c05080cb02ee0a5446090a904d6182cade40418116) (ReplayFast.packedGroup 6 0x1e406d8a1703ba02843a98a9714f6496c059406d8066011c03c80db0e6600f40208a7300fe0284296951f016e02e421a8fe514de0f4c03640b988ce08aa05bc047006647cc7e596a50a0d02ce92c853f06b101fe98780208083008402380330142010401c8a3300fe02cc9ea960d0a4205dc1c38aa915be02d6305861b1bd102ce0238041007200cc03c80b3004101fe0238041007200cc03c802100fe02ce01b80b3030101fe02380410072008403f8739069e4abc4848519146101fe0238041007200cc01080df155a00e41a080790f4a2424290839f071a080403f87571eb653142e1958b1cb5010602081ba81470d8c54b8a83048d0106014804108ce008405180b5166e182caf98bb4816b028c014804108ce19f40108047006602cc0ee80db016a2fbc5308c2f070a270c6008c2b277611cc0a2930a816b008401980a10c160e64537806c81671ce477540a3805201042338021008e00cc9ea8ba50a4202cc0518661071902ce014802127aa2e94281804108ce07740cb40a383b62aa447c8a2f0f7e2c32014c021008e00cc00d8af50052028c484404180821842051c73900520e7c565407f94aa09d4514405d80f20cbc01bc0c10fb10086023807f01b607740108cc7181600cc0518733007a00dc92d8a7b24b22fda01bc0470042302c663807f0146036c0198733007a01740ee803681470284668860b00ba00cc6308a9102220cbc72a8f5507ae112465a904308ce14b4b4d95890a0d01fe0198079004231845488cc702222b3c0c040378c922fdc12280a31a560d74aed8fca8043290401980a10042318c5f3803715b601e45479492806f0084023805d00664c32010c1d5008e00cc5958021006e1e9436381bb0166077402e803901b6351403f85030a9e22643ee80b502223f0c097808102ca059ca8f83d1017e285c0c082d90d8e1e9415b82950492098412a40b58c1603aa03fc07f016700dc02387a5006602cc2818079151e1d5c1008180816706ec01b80211656075402380330a9e225443780b304020e9448c8daf1d46261c11783a9087e2b52059c03300f21aaa03fc047066200de050817703aa535444b87e31656011c019803700660d8c03f40378036062c01440219656075401980a100420d741a3803700ff535444d88bf01be032c30597071e1a1904954912700fe3074123403799ae24d4644402180660d6459580470066028401091f3003629e403c8a8f0c1640f2010cb2b03aa011c01980a10042006c1a2803714f23214a6a851d112e1f8c4c04021808e1e94019867303ba00e46a280db0586091c09f837101460b4c76e80212d09028e01c87a51a8a04fc0798a1714e6501448f849104924d62047d2fd007219ca045c34f109901c6989920080db1a4463040478066037c050804700e21f9c0458afb224e2a5c7d482470a0601b48ea84670e95022e019807116d6023c01980a30742022a051c07100662d62047c03307a901c60238071011e028c30783a72211028e0478071008e037c05080a305ba449c7d4824700da47542338cba8147023c03880a101464ab468340a380e20e6404780470c164422047c08f17460d3c529408f806648040478071074e183c28f81d518f203aa047c071074e183c050808f15222a4c0718a910a3e12343458a46811f01c41d380330117292490040718066016e1ea90a8808f02840238b390682037c038808b06e6023c151805b08b23c54466408f81160dcca1d8033008e0d0457d80e101b60104120812903921bf42448e4a8117011c1a0803315f60384020840300b604a40e48fe500660d6412085d90baa1bf40e4812908ce1b1c2cd85a7224a0eca02dc07100b60a8a038c033008e0d040508b390b7e01c402d8ba52bae119c1b7837c80e3100c0c3405b808200cc1ac86c7008e0d0457d80e101422ce402d86f90dfe17ac46688130c0e119c2cd84370766002c539832710d241e202dd19d00660d6405082950682037c28195d708ce10748ea83bf000616cc11040478142011c61680578066028428a8b9d149a2f6403981bf02ed011e02b80a105ba016c0388e1f03ba0104369803301be036c04080471f963c9437c870101f60d6415187cb1bce0c64195811b2155011e70f81dd01b6020429780410da6037c06584e509d6022c37986f9004a08a479790af008e4632045c1dd00660a5413583872b62151445488e480e32f940ee80410066462437686ff0e020d6453d819503320a541098919040618c447294870485016e05082dd00662b447dc80a300e22c0a02bc3410066583402b87d5068258340508387228e05da02bc0a119f901060198362807f0f0c26a87090efe3014921403380b6022c000803304d2010434f8361039203f41a0869b01b603841469271016a119c6e8840d0a820edc1718a7a8067016c04581c9008203f400083410d3e00cc519803f08ce512c059403f8116010402d869f06c2022c000805701be00fc1b9805b1232072402080fd0d361a7c3c480db01c20a5404784d70b9610746e8966d0205023e92481450162085c299408b8082016c34f80df01161a3c26b808f06025aa46e588d7048e3b64893408f8082016c06f808b0d1e512c233808f23aa1a7c5fb8dca811f015c18689190082016c34f80df01161a3c26b80a10066023c22195bf11ae02dc127408f8d3e)) (q (ReplayFast.packedGroup 6 0x41cc22f8488808329ec1b98043000600a43768033007e02841e7834101c217ac03683f9032a1a9c02040298086000c010828d01c2036c0198075147a1ddc363805d08ce134403480910de200a4b3d80a5092e02cc53d8f03014502ce001804300ba13440528497004200cc03a8a3d0d8e038406d8777051a00a4b3d80910de21dc4900803f0142252c03485190a92225443784671c32107c03681ef01661e2a052c043004200cc03a8a3d0d8e038406d8777051a00a4b3d800301221bc43b89201007e02844a5805d00d214642a48895245e119c33887eb1ffa08340db86930146386403681ef014a02ce53982e7255d028e7888a73135d00a60488771000601742338021006601d451e828d007e00a43f5964f1ffa0e0c0db86930a5e3c42014c00300860174268849701221bc43b8802100ea00cc03480db0146099c01490708147008404891a90086000c378877500ba103420b803300ea28f4363952101c2036c3bb828d0b2e09a40e287f70b790246001805d0086105c2338021006601d451e86c701c2036c3bb828d007e028438285991cd25a1c74b96292a6218d42e1837504d101760218021006601d451e80e101b61ddc146809100ba0f8496385c301660ddc1e8405d804200cc03a805d14f60dcc0218a3d0d8e038406d877700060a3401f853704564b7c7344091806601d402e8a7b06e6010c51e86c700061dd437d971701ca135202ec03300ea0dcc021800301be116404886fb00b902461b9845b008600cc03a8a3d0d8e000c07080db0122028a059c003006601d451e80e101b6028e9ed808080eb010c001803f00ea1bec3748417017a04248939059152d01d60018021051a00fc0509127152e140c696849500ea119c65b83cb0ed6186c3038d85164101d654b850300af00fc050817725ca0bf412b8e6c808700fc01980a106c63d7454b85030d524c34972852905fa4e92001c0a102ee01d41a080030cfa00fc03982fd00ae4f540214075800619f4010828d007e00cc050817723e63d74900807300864abc073834f03dd010e0398a411746181c0ea801fa2da38ca001c021051a00cc051801f01660d8c1ac92750d8e010c03a81b7028a0c9c1bf80b504d2000c2b4875a80eb038406d833f016e04942398726808702d407080db00420a3405986cf0066590406f801f1e5a10740518f2306c61f7c01f80a104d2010c14b8074808711cca329718800700cc0598359003e010c07080df0006156c7968276816f008414680e101b600cc040833f1a4a09a4a4d8571060d02d601980db0052028a059c033003e47cc021c3410e123d7200fc021051a00cc05080b30bca02d400f8341147a19c43638042803f02d40108033051a007c5dd835923e5007e05a80a1004202cc2f286d3017a037c01980a3253600c4146824d23e60d6437e86eb20f60cf477f9113285652ec32f801f05be16343a08659226d02d60508021016600bc01980a32536038406d94130c023494040832723e60384010803301464a6c05080b3005e036c3008d25282602040a285f7051a179406f8c8d2856444c17581ee8167008401980a325361aba051c0a319ea00fcac840a381c200fc01980a102ee0e1c034861b172e1edc05980a30ae502ce3ed92d90999028e019806901464b7c02040a3972e00cc03480410b7e02840bb83870c3600cc034803f01be0464a2a884910ea028c233841d07be181c99a8cf0814716fc0518021051a038406d803f0066037c05095ef0e120d6490785cb07b215ac0b5855b1e5a20e2051c0a301c2066471f803f0a5d028e81f803300d200fc2668040811f1a9c0c0406d88ce10da02ec3fb191901060198079007e06046a0805c807f00cc01f836300420a3401f80410df21b9c3d2802101be246403685a30022023c3ab87210e46519413490e90549023e3a784fb08de058a036c041007200cc03c803f068229ec2818e55006e4f54547405d806e4fd4547403f806600fc7ae8021039a00cc023c05d0ce64f542818a96807f010434b869d008e066c3c187a50042073401980a101b6038401296c300da28f4a908777130e00fc268807f0b9256a4330964d0a6101fe51e87832a6216d4338404780821a5c3d28021039a00cc06d80e1004a011c08487210e460ae4300806d147a47c4b718467042101b6047930f00b9011e36386e505050106020801b1ada01040198f5c80830104023846700661d64a8f913b05ea1e941b191f2808f011c010803300da1d64a8f85032d36141c0e693d50ce501de21984350ac23b3a036c033224e0d8c01091ed0f4a011c06d828d174a4f544da868d186a4b5c0148fe4808f00cc020805d006601041b191ed15e600dc2dc4041804200cc0ee921b051a073406d87592a3e0d8c1ac85070a061e940d887230d7e122483984d508ce086a014c03d0e65008603680410042011c019801b00521d642818077255e480203bc2011b5d01b6023803300fe02cc85480b50182028c059803300fe02d406090a9008e010407080db0f4a351403b83590d8e01b4040816702d617b4255896480db00cc03f806d016602d491180c0816b00cc023804100da038406d832f2a1239541ac83630bd61e9436380b50102051426a8467136a10ca05ac3b11e0502ce03f8021006602843db8c2518ee05dc05a838680db01b402080470066) (q (ReplayFast.packedGroup 6 0x2bf458481a103ae1e841e6932d109221d4222930481931a5c34e81a702ee052c26f80390192039457e8b0905f20d3c51840c98d2e1a740cd81a702ee2d2c34f84df00720e6c1d2899f0192038c0998bbc810f170c08480870476059a099c1391245035634f80d518ee1a7c06a8c5d00722b7c3918c5307121c8463a81330a1639ba06ac7230e9e1a7c01c80d503963ed206ac07901a9072e1c2839b15e101a60e58068840707fca9442018b163fd20d8c795093503b631980ec83031e0c111417d8f520b6a0b9c1b10195058e65081aa823f466c2f1411d86821faa089c4650a71036e936811e806b1e4401a408f8caa09ba03fc29b2d1d011e65381a528c100de01b85370dca1be420b84fb02c6188c06e40378de21be42068417011e00dc02386ad02260f12023c697030628f40234037811e01e437286f10df2134403f8697006e00fc23281a70f6613e476f403781b606b40b98037151e138c2a587a311364c4c98780d323660b940be84a51121036e821844b1ea101fe03c86ad28e204741e2807f065d023e03c86f10df21064206841709a2100c36985630b2a1a742ee80db023a060404784cd0d62108c2499029040241042cf8202823b05cc01b8a8f09c6255c44d9313261e46cc172889102a2047206dc419081a105c26886d301b600dc54793130f822b4206dc08f0416036c0c0420b849a08cc7a6842320523b5c82096591ff50226a40889911b6209c3cd834d026a3784044836527e5080e7fb935d0939023627282a9277215c425d8dff011a19248e442018402080c83682e520ed080e17782e9220908067fd8807065d0726ad481c881ab2a3c06481808007000c06a40b5800602d2048c003012104f6001813c8097000c02541ef80060daa0f6c003090d064e001819283d3246410a41df923216120eec9190c59034e00180d2839324643bc41438006050a089c0030225071648c910c837f000c40c41bb800628720dcc00318ad06de48c8d348363000c83a41ad800616a202cc00300b106ae48c90388343000c488419d8006371a0cbc00319a9065600189e88317000c4ee4187800642d20c1c91912cd05fe48c923082f7246421d417592323e7a0b9c003139505be48c892e82d724644c84167923226320b2c9191315058e48c8986829f000c4e9414b923225fa0a3c91912dd04fe00181de8267000c50441278006281a092c0031415008e48c80228233000c4f241158006279a081c00313d903fe0018a0281fb000c4ff40fb8006273a07cc00313f503ce0018a0081d7000c50240e580062782071c0031429038600189f281bf000c4e640dd800611c2007c6c7001d036e56882010ead03668a790a30afe046a06bd35f1d79035613390b88197000c14f4093812649c2008c9190e3e1a7400889911ab618bc1b940c58f521a3c7499253051e0b42060c0151fd63e0c7db40bf8f4e11943d940bd86a214a205dc72d2a4902e67989480800b2e4c0028baa803b0c8c56e4005a61e02e400183412bea001432986c7003a1a8456e931281730c6c5d886c7261e0d0464686531d264c4c26a838b29ce2e0a05bc09f08f102d60c984da81670d8c0e640a5800611d2051c1350d720cd43318320802f56fc1ea8b3d002e4262050d14d08963eda029c0030ffd010e05180b30086194c3268655009f3d7451e92530b85010e02180b5009e014c6178c0b0f3a02840308df501ba11940524053808602d402780a1016e37d49a28052816f37d420c8465008602d4027806123e6006c1558d672765010e02180a39bea014e20c91f28087006c6fa80b500a6013c050806108ca010c85080a10b52018478381f30aa2028c44d854323665c22051c1f30aa2146444b88a1236e22f44258a11079a028c3a68a1a8087221c7948519008502d60278df50bb6106474996e90d8e25441bc909923e5014e027906f1bea0534059805317ee56fc8f9404f809e014605080512d62513c1478bcb061a4c949fe82690ad20ac4125405380a2176c3d486d6809f028448c8df5016607345e5828f00a608fc886804f0172176c384405380a60c5c186866f01660094050922d039a37d448c80b50f5219ac84b96c724a60c4c134819908221f3493e8e18816b02cc14781cd016a4284050806123e602dc85a40b5855e02ce20c8df480a737d420c8df501425ac4232804f051e014c1338bcb245a073405a81ff123202e43d4866b07b6174c84b8d890e1232e40a78e09246a13f428191f300c23d9405989e88173028403091f3216a12a405bcf0700e602ca05ac41b1be902ce05987a30f2a2e8a051ca1919a6028c65f40b38a92226c45091b3109602ca048c9eb012102ce0ec80d5015a2d4c5a287971685029660589ff124e307a051c1f3276502464f692af13e5020e2eb8a2480eb020c992406da71a07a2034c09d26f9017678f840b22b9015e039809f2e01010e4e98a57110e07cc8db4041826204cc3dc403f80060a72019c03305b2402a019c861030100a6329819c80431a149284003807e000c014803306b2038406d80211c3e02040a284d508ce140c1a08056804300fc00180a100520f3c010828d01c2036c0198041076e010c1b984010629010e00180e1007e028401483cf01b601041b8845b14f50106010803300520d6401f800301420f3c14680e101b6010423384d50e7a) (ReplayFast.packedGroup 6 0xda009c4590011002e00586530012119497884591e5a005a005c00b00260a3c00486270a8a024c00a81e70025005e004834108ca09da00ac0090ca6116423292f106b20fec002400b801211941b080050a520d04232801500164c3c09e4015868201cc00581ad01ca4c3c05c8a40801714140704009a3aa0024134800b002700b42fc400b8016004c016865300862aa40308087019203448d988471c62005c00a4013802600b400491d5152e016c1348dca802700248ea8269005a56fc1b980090ca6100c00982cd0da6014402dc02d0012026c3b387a923aa5a6c13480f280a318dc26985cf00e622d47118408806f001495c401980e603940cb809d070100561c98a96802700b400491d504d2016a005ccc900130024000905b002a0a3c00c84370016004c6a740198ad215846e040158012000403b8015001610dc394954f06c60d643d481c70b1e17ac98f40158012000400a807723aa0a9494882090f96157c2b08563086e004c00c91f70f920d8c1ac82c90da61ea418c86c7263e0cfc1fe8a7324461a9c06b80a10ada036408d844b1edd005607c819e8013002421a8603002a002414791d7013500268ea8015006e026c31d865323ee1d9c1478051001201bc03a83730132061c041809d015e11ac05f4099800614dc0f5407581363cb420e80c52be901be037841d06e5014610f83af0439002601b8653002a475414791f70136414cab58a97158618ec32a969b09ca023c16281810012004c21b85e90ac208241668faf00ea112c7ce8fa100a23e2203ad11122364364028c59f1d0900de0308059002a47548fb828f0ca600dc32a92f108321044021803b00c201d404c92452802165402893fd017603040e4405180a21e1c8fd40bb910e053c51581f31a91026602189b50a6e3ed203ac04300ea26d404c86c080eb010c01d8061248a50042ca80bb0e422c8c03a80c1129e06ac3c38431004503062818a33110e053c515968901a102ee0218e9c806f4bc420c8043006e11a200ac0151c42471c2c984810136002c3b385b102f6155200ac37301f6026c3b38deb01761a3c060905b005a03f400a8ddd2e1a077412e401589a62a5c0a1801481fb03ec04d87670caa00b4b4d80f3a15256fc2e19098818319540aa40bb801a006466f8206805b02ec5fb80c10f5200b412680fd013603cc3b38dcd02524e2c21c40fda5e210643298a990e1103ce12680c1005a1a3c04d876701fa03cc0058013287e05f2079c24d005a0304347809b0ece03f414a8583017612cc12380f3040e0c942b0843708ca4ae2079c02d01820934347809b0ece03f43d480bb048e002401e85792d4a066407940fd8b62471c2c9800b03bd030605d802d01fa091c32980c125e2106485f40c197ee0934060809f030d03f605d802d048e09345fb8205243204a4434809b0ac21a3c0058583086e12cc23295f4805b02ec5fb80bb049a1c94000802d040a21a42b0800b086e119422c845d096600146e681b881f7254407cc5610c0610da079c24d033a030205dc0f901e64754232824d24b238a4396958b289219543298c1d011e043407d80bb0a8e4c7c1ac800108420b84978826d04be36da05dc36306c202ec0ce40fb8dda136a07cd1d508ca4bc41268341183a026a079d1d5049a4964714872d01e61194978834102261a3a079c07323aa1194ada91d508ca4bc4a2486531d7d039608193d501c1038e8448749043902be0c38f0703e63a544a680d3015e30e2067cfbd087e3f12057c0af015a4e8461f87bf14d1032607e80fb269e1efc07f800301e5021e60380f9181602bc90880cf18221e6c0018c0e810b139c047405d8196377c01f4059a0763aea027c2d701ad00e62209150806f004438440358f221acc1e080350346589c44086390db90076b3f94d50ed2484a001c011000600742508da3014900760018001003a430ca948011123e57046d7816b136e1e944da8357081a159c01b803920de26ec13e8fa2807309a45fb88f2806f000401f835b0195000e00e80111b5e15946d48341123e1d6428187232a3e1e941ac800308ca02fc89d8485006738044b28fe505e63954539818f0322145c01e9619051e0162001c011003a36bc2b28da9123e2a741ac81ad02d6439c1a087590a061c8c387951f0f4a26d4065803f006e00e4a43840d01ba000c0638463010a441c20f804f00661212027c177177a1e7c9ea8cc52dd6326201cc011007e00746d785651b52247c54e83590e3a10340c14037802235b200ec011032635b2008c01d0022037200ec01d00221a7c01c80370149007602787a50eae1c840648011009e021c34f80390f4a04fc01f88eb020240ba008c6970d3a069c027936d002202fc53d40118072013c9b6869f003a013c3d2875700ba1a5c34e81a7099e038c796801102b1017634b869d034e105407186f9099e1a7c01c80370136356c39086e5009e3b7c02e801d803a3ed2071d4a5233a013e34e8697009e069c0cd803e81ab1e7c04e8046809f1a7c3a787a5037a10542a3804f23e5032634f803900f1021e071869f01aa032434e87a50a8e170c26f8039010e0d0c82940878396021c39c40e381aa1e9406485470b861a7c01c89c90ce5032606a87a52b8a1a5c34e819b034e05dc5a580c901c62ef44ad81ba81c7032434b869d034e05dc0a5803901ca)))) (q (q (ReplayFast.packedGroup 6 0x2e8a033c06d00821e6408180671566056c91540678062040c0ec806d00e6153c44a886f112e22f4ac28ba300be0284003c06d02060764018802d080601043698a410036073405c855d06c6019c0328063059a06a4098813700fe2e6404d8619000d01161138031020601b41198093168901060168103148207440368073173a01045d1860725e6007c2bf89ad0c2e185449d840306da1a0c5cb4041800614a2003c103172a0fb402281a912762904032813502620524a408b6f00fe226439e887f172e01dc23b8007013a025cabe80410d121a14225883b076a44c2003c403095e24ec08183e510c6025c0034067972e019c1a0879f28fe4fcc44c81110216236c004800100fa25145cc8103027a018c032893b03aa1e7c03f894d003a02a45ca8a6d0f720fb43fc88c5010901f61a0879f02064fcc088800928fe226c45f8899104e042c44a852906ae0262033c10300ce07541a0879f172e51fc9f98899112a226c088810b104e22fc004809900fa0d5c00e852880fb03340318065127607641a0879f28fe4fcc44c88951142044408588db10de002400083570a5225142e285c100fa026e0668097173224ec5c987b914da1fe422b88c5172a0fb4042407d8ed21db430a91c1075a1a0403e92628133018c032893b03b20d041b08b6f0da60ef404f80cd07c601f43dc88031166026cb4080992cfd026e1de806300ca48bc3cf815703b2026c30d809316c209e405185ef0afa078a04dc0990135027e03180650f3e055c0ec807f01a602a43dc880311660264860809b8c8615f46ea859d0b9902663b486170275024e1128d78811f0d6c019408784fa09fc1b094e91a65018626181b3001101560a8804680730d4449f402ba3ca292c39e400996be00ac5928b6500122d640438f5d27a9002602a8b59010e01845b28003007203ac09293d5255e0e2c00481268073018459f808716ca01b45ac81db0a9e2284425891b1cde01540018b5700130d049a68233147a1dc43be82690012036c6d4922302ea38742c9803880ab015455640878a322d92030c26b0065015602a8b6900062d645b281cf00da14742a788a1109638c45b540578b82185ca35405596ca2d64b2486d31eb9014604e84b6805701b4305807316ca014408a879f03b24b0c48b92f3013e46dc44c8895112e22849b087690eca186430b861528c220b4445880f10da06940d480a9015600ac226840b0b02021c03084e108524c6c43587bb00aa1fa4153815f00ae199a030c06108524c6c42d87bb109e1fa423f83dc810f07840f2826280c3120c42783dd08fa11ec93140578b02102c02b87fb00aa524413181e506ce001c030842910ce216c456884f040229d4077406189c2120c467820080af21ac46a84290402138202ac80d0ff608c4a48826280a32d943cf8609022a076402892c3262e245c979801f112e4d841ca86170c2a15fc407809f036202dc054802b0816015413181c30d0a306a02ac1e50462202c8dd885711461a0c1ee40518e622d02026d3df1bc21dbc2d092288093000c1b14015802a4bc201dc2330065005601d8015022e40ea01dc0150092106401d811703de50042ca814d04ce00cc01280571202058c3884049953200560188419007601340f7814d002a3a2c02b40158076180c20c804d029a099c00a81ff03de0abc0db817f0be6015a00ac7b50c060534028803b009a005413393090ac601541638989123e18fc024405589862d7a00ac04d04ce014420c903f0cea00ec02a814d0c060d2c00a405580c2016481f89a303664bbc5354051a4da00ec20c814d0f6a52c48fd800103fe1e1c02880552d860aba042d08108963d8203bc24d0061017650682df21a90016002805c80eb00141e7406f800a07b2036c00502ed016e002833280af00140df4055800a2d3a028c00502e5010e0028f84807f0014438402f800a00ba01cc0051a4d00de00287aa8067001401f4031800a032a016c0050149005e00280dc802b051c19b4013800a458a005cabb27aa2aca004c3c500da000cb144005800a0024000800a801300540048fcb00261034a528f250ca60a8c31b94ad036a227c01c80ce801700140058362802b002c00a855d000900563299563001200147e594a5049a004c2018f2505462e941a08637052a0394135809f0ffa2fdc13e8784802700247e584db0017002c0098403000a1be436994a5002a194c3e58009054618dca5680310b9e22d43fd8fe503f10056004800514f6002c376808f0c9a1ea40098d9d1c02000c00084d112a6005423286f906820d643c7803319b500562778db48027005400283410012000c5d295b501ca4b940338012802b00249788f2480272934476813c800b002489380090026005c04d85bf000a119432a801512ca1b642949171060a1b1c14790991eca2dcc02b8194802b002453d80131f960014206809b08ca005436984d711ae02c436880852325005600b8005080618dc00a85cf116a1fec0048a7b00263f2c29480110c9a19543728d9d005a132c700402d849a07dca56923b1c02396c8f140178012005a002c009000a005e32982a2800b0024009809b002a0dcc02a840b0009005600980091e49004e978841900173f2c004c65300121194978801307f6002432a8465000a002c978809b005a00544098a97051e038a00ac00908ca) (ReplayFast.packedGroup 6 0x6007800100120044003834f00da1e84039800b031a022c04e80e0800300040038077001e01b400185291b960d54039801900b2006c0708abb2b3e018c032809d0576083c4228849034a02b405486cb104e1f940c2804d16f1006e3df80068033000c00780771b9600041b08073000e000c294835500661efc00c820f0e460ac446e4001800e003c036801b000600c401180330a52017c0e682770f7e080c000934701c2393c6ba8bc7176a0fb404382688023000c0598030801f00b40088025000e000c07391e3149a01b4529934f144a4d0403b8a3702d24e5c0b7800f00b601cc476801f068200cc33e8da926990046012852900ee28dc0038a4d01be01b45238039127e00440048341003a235c5298a250d960e2451f4025800e4c4c52640218a3a043c0234013871639ba008c3b903b21e5434294e50a364c3c989801f2c26225436a87370c720cd2007c1d903aa037a006c0071eca01ec5248d36800b00442818105000e004c2978005001a003c7b2400d80220d04082800d0a06004c29b81911c3e00cc0b28081024614bc0188147046a09a404a923b24da07fc046843109d619ec2b792168027000c00d818701063c1c06a801280230044016802100da140c0828033000e03949ea82f9176a480c826803f07da4a5a010c06d0a06000c2978005000e06b46e792e500422672008c503001a04140088357000e4f5401f4011801a0bec0008031011e24aa007c4052dea34da006c027001a00c401983630dda009403a8359000e0d04007810504d20d6c140823307ee0cfc097802a801b00cc0078025020a001c00886a90dca1bc45399405005e003407a80f105e20474014402f8062001c082826906b60a0411983d1067219c4014d30f007d0046004800f002200c40128007082e04142cb826906b608dc1198dad18b604bc015834f127a00a2015c06d261e127c526402980e2001a012c0310092073403c401180f24bc40078009006e00440128029153e1d641c78fb4804b004401b92f1001e00c40048025005e00cc01a802b0f7a526a01ac031039a2ec4646873e804b4bc40088037001e00242768c8d0069004601b92f1001e0024012873b09b60044003812d176232341ce8d14806f4bc40078031001200dc134803d004a1cec096403d953e00bc014803b0a4d00de281800f006200dc33e84db00222ec46468033000e09a411982ed170500de0188037039a323418f8c9a806f00dc007803104d202d401e864904fe00ca01ec32716e100de05a803709aa05145b84037801e00c4134864904fe0024978804f24e2012a01ac7590e7e07045d8400f806600f409580f10062099c06d926d00f24da491d81f10012041408e8007035a4c3c01a855d06b2000c5de800f0722441c1e38907108a208c25382f6806b07341c890528057047c203802b09e60172015d08320ce0b5482f4027881a00b2011c403005900861c58524803b007426d88d706820074b4c92f1176d00760118007017a0024010812300ee56fc8e188d7003a0d0401391af2a2200cc015835b066e2ea407b402baa2248ec07b40278046001c05e8009004201dcadf88d7003a0d0402980330246048406186490282051c11a8269012a49b40ff856f120a479a011c007017a002400e84d6804301dcadf8007017a00240cc850311ae00cc40d818700363c1c73785290f7e491a00ec34100ee006cadf88d723e2007401b8023004200aa011c8d70682458403b808f2b7d008693681ff033207d43158016803b47c4159916123ca37bcb3583f306b649b40fe82bf0332008cb558dbc800f2e740398007174600845cd80411482007403681032586226443f86d3172e1a1401a80a7095a2e645b78477005500865d1806d02064b0c44d88bf03b200c402086070f262d146ef8b810e262c74719401d948201043698007006e2e8c00b806d02064b0c44d88bf1132221401680270c0e1e4c97c8b45173218cc1f6915922be07d45cb84a322a5001e0208021156601b408192c3112a21bc0ec801b000e0072013c3df002e113c020810500422acc03681032586226c45f802d08062e8c3038793168a0f9c82b882916de0664297819900821b4c2728b970e7a135c4ec402180da040c961889b236600840348b94804301145c0815b00da040c96188970fc60614082895b168a05e40138b9b004205c474e8899110a0104028842b00ae2dbc0448a4080af015c063803100821b4c22c8067065a37bc01281b31a3e2e5a033c203242e086469940578d361b22028c031005a0ab482b80ed07be0fb41f78203065207a43649216804f24ec036802d0806040c4ad8b45008a2e04961889511164ef420f950f02b6226c8d988970fc6226444280410f3201a47398051030a109c5ca8027015603a482b87b107be0fb4816404580da040c961889b117e46cc44b87e311322214018824d005a100c02087991276011440291f7168a2e6c02b815d00d239cc0288185172a009c05580a900de019c4de9383083e11dc074920320ae1ec426483df2059019e01387150e32114c2e287ef0fd21f143dc810700d50086036810300ce2e040028b9b00fa4b0c44b87e300422acc0ae8188804301b4081807d2586225c45e803100ce2e040028b9b006601049ba8ba300422e5a03ec03100ce2e040028b9b0066142c2848ab326ea)) (q (ReplayFast.packedGroup 4 0x82002c00300120004007800703a6002c008835506820d24294801900da00cc00d800d0d8e1e8400286070c0a17fc4ac80170c6600548f8833b00262f3491187690d6e1aec08290c102a60db200ac6c70a7635f43198014800b003c00381d3001601cc000801106aa000c0368019006600241a083490a52006c00686c70a7635f42a7889b117e245c48587690c2600145dc8013002b005413e823507b607149114013801e001c0e9800b000200441aa800300da0064019800906820d24294801b001a1b1c29d8d7d2b1a47c419d856f011e2f3409781af235e07f425a84bd07be1992002c07300da4bcc2df89170c26074c2a7889b117e242c3638d7d0026007c5c2867d0e12007400a8061067600148d7401d84fa05840028288802b0ad4363853b04d20a2c00a81ff03fa1c9c10c8c031cb610bc90b401b80e601b49a08169103608cc9a688f716fe05b438787710c0e0a1471985bf0cfa07ea00cc00f000e00040e9800b002201cc001800900ee024408c8195103600ca008c06d00e6153c450884b2b32001a005c0030012003c00381d300ee0004036804317b2038459b8073246e00cc2958abb1fa605a440d823306f63d945bc82a11196246c09a876927f1000e007800703a6000403682cd00e6000c0218bd90a2a14aa001c5e7000d) (q (ReplayFast.packedGroup 1 0xc40028e9d031600ec8fb80330a6a09ac006801315822abc30389ad003e0ac430a8c4b21f9004e04e80551ce50036039806d219a181c5608bc3013a) (ReplayFast.packedGroup 0 0xb00060024007800703a601b43d08077000201cc0088349255e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33767 : (runProg 6 (evenMask 217) (s33767,get4 s33767 0) p33767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [24, 34] [30] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h44 h70 h76 h84 h88 h94 h96 h98 h102 h104 h106 h112 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33767 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R Z7066 u118 118),(R u1 Z5 1)⟩,⟨Z909,Z4797,Z909,Z909⟩,⟨Z1817,(R Z5359 u112 112),Z1817,Z1817⟩,⟨(R u38 Z2761 38),Z6338,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,(R Z7263 u118 118),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2099,Z5585,Z2099,Z2099⟩,⟨Z2968,(R Z6622 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z452 65),Z3992,(R Z7632 u118 118),(R u65 Z452 65)⟩,⟨Z1323,(R Z5146 u96 96),Z1323,Z1323⟩,⟨Z2347,(R Z5865 u112 112),Z2347,Z2347⟩,⟨Z3117,(R Z6816 u118 118),Z3117,Z3117⟩⟩,⟨⟨Z690,Z4440,Z7837,Z690⟩,⟨(R Z1497 u94 94),(R (R (R Z5247 u20 20) u84 84) u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z6083 u44 44) u70 70),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3256 127),(R (R Z6941 u44 44) u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,(R Z7125 u94 94),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z4890 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1873 38),Z5395,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2829,Z6426,Z2829,Z2829⟩⟩,⟨⟨(R u38 Z266 38),Z3764,(R (R Z7348 u44 44) u94 94),(R u38 Z266 38)⟩,⟨Z1235,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1235,Z1235⟩,⟨(R u34 Z2144 34),(R Z5662 u96 96),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3006,(R Z6695 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z491,Z4140,(R (R Z7680 u44 44) u118 118),Z491⟩,⟨Z1364,Z5192,Z1364,Z1364⟩,⟨(R u38 Z2363 38),Z5978,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3153 127),(R Z6854 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4550 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1515,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1515,Z1515⟩,⟨(R u49 Z2598 49),Z6110,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R Z6976 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7167,Z88⟩,⟨Z1065,(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),Z1065,Z1065⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5486,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6470,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3826,(R (R Z7442 u94 94) u118 118),(R u79 Z341 79)⟩,⟨Z1280,(R (R Z5072 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2225,(R Z5731 u96 96),Z2225,Z2225⟩,⟨(R u127 Z3045 127),(R Z6723 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4216 u20 20) u84 84),(R (R Z7723 u44 44) u94 94),(R u79 Z555 79)⟩,⟨Z1394,(R (R Z5209 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6026,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,(R Z6885 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z752 79),Z4708,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z6168,Z2652,Z2652⟩,⟨Z3341,(R Z7005 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z7222 u44 44),Z141⟩,⟨Z1096,(R (R Z4948 u76 76) u112 112),Z1096,Z1096⟩,⟨(R u104 Z2010 104),(R (R Z5538 u96 96) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2927 49),(R Z6519 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3864,(R Z7584 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1298,(R Z5111 u112 112),Z1298,Z1298⟩,⟨Z2318,(R Z5773 u106 106),Z2318,Z2318⟩,⟨(R Z3096 u44 44),Z6751,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4270 u96 96),(R Z7794 u118 118),(R u15 Z634 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5229 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2526 113),(R Z6052 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R Z6908 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1770,Z5313,Z1770,Z1770⟩,⟨(R Z2696 u84 84),(R Z6252 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3446,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R Z7096 u94 94),(R u65 Z19 65)⟩,⟨(R Z914 u84 84),(R Z4819 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1828,(R (R Z5366 u96 96) u106 106),Z1828,Z1828⟩,⟨Z2768,Z6346,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3724,(R Z7270 u118 118),(R u1 Z213 1)⟩,⟨Z1168,(R (R Z4991 u76 76) u96 96),Z1168,Z1168⟩,⟨(R Z2107 u33 33),(R Z5605 u96 96),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2981,Z6628,Z2981,Z2981⟩⟩,⟨⟨Z462,Z4032,(R (R Z7641 u94 94) u118 118),Z462⟩,⟨Z1330,(R Z5165 u106 106),Z1330,Z1330⟩,⟨Z2351,(R Z5871 u112 112),Z2351,Z2351⟩,⟨Z3121,(R Z6824 u44 44),Z3121,Z3121⟩⟩,⟨⟨Z695,(R Z4456 u112 112),(R (R Z7844 u44 44) u118 118),Z695⟩,⟨Z1503,(R (R Z5252 u20 20) u84 84),Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R Z6088 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3260 127),(R Z6959 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,Z7141,(R u1 Z38 1)⟩,⟨Z1037,(R Z4907 u76 76),Z1037,Z1037⟩,⟨(R Z1897 u33 33),(R Z5402 u106 106),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2841 127),Z6438,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3771,(R Z7372 u44 44),(R u15 Z302 15)⟩,⟨Z1256,(R (R Z5057 u20 20) u84 84),Z1256,Z1256⟩,⟨(R u34 Z2154 34),(R Z5692 u106 106),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z3014 u106 106),(R Z6703 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4190 u20 20) u84 84),(R Z7685 u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨Z1371,(R (R Z5196 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2367,Z5994,Z2367,Z2367⟩,⟨(R u127 Z3164 127),Z6873,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4632,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1519,(R (R Z5271 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u49 Z2610 49),Z6124,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R Z7172 u118 118),(R u1 Z92 1)⟩,⟨Z1074,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1074,Z1074⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5518,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u104 Z2891 104),Z6478,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z349,Z3831,(R Z7480 u44 44),Z349⟩,⟨Z1286,Z5078,Z1286,Z1286⟩,⟨Z2237,(R (R Z5735 u96 96) u106 106),Z2237,Z2237⟩,⟨(R u127 Z3056 127),(R Z6728 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z567,(R (R Z4232 u20 20) u84 84),(R (R Z7728 u94 94) u118 118),Z567⟩,⟨Z1400,(R (R Z5214 u20 20) u84 84),Z1400,Z1400⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6032 u70 70),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3200,(R (R Z6890 u70 70) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z759 15),Z4724,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1628 u24 24),(R (R Z5300 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2668,Z6186,Z2668,Z2668⟩,⟨Z3359,(R Z7010 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3668,Z7232,(R Z164 u20 20)⟩,⟨(R (R (R Z1127 u70 70) u94 94) u118 118),(R Z4958 u76 76),(R (R (R Z1127 u70 70) u94 94) u118 118),(R (R (R Z1127 u70 70) u94 94) u118 118)⟩,⟨(R u104 Z2066 104),(R Z5547 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2940 113),(R Z6530 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R Z7600 u44 44),(R u1 Z415 1)⟩,⟨Z1302,Z5125,Z1302,Z1302⟩,⟨Z2328,(R Z5785 u112 112),Z2328,Z2328⟩,⟨Z3105,Z6761,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z647 79),(R Z4300 u112 112),(R Z7806 u118 118),(R u79 Z647 79)⟩,⟨Z1455,(R (R Z5233 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u113 Z2530 113),(R (R Z6058 u70 70) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),(R Z6914 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4771 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1789 u33 33),Z5332,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2700,(R Z6276 u44 44),Z2700,Z2700⟩,⟨Z3460,(R Z7033 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7106,(R u65 Z23 65)⟩,⟨Z935,(R Z4838 u96 96),Z935,Z935⟩,⟨(R u104 Z1851 104),(R Z5372 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2775,(R Z6405 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R (R Z7285 u44 44) u118 118),(R u65 Z238 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2122,(R Z5648 u112 112),Z2122,Z2122⟩,⟨Z2989,(R Z6668 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z475,(R Z4064 u76 76),(R Z7658 u118 118),Z475⟩,⟨(R Z1337 u94 94),(R (R Z5174 u106 106) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2355,(R Z5954 u70 70),Z2355,Z2355⟩,⟨(R u63 Z3127 63),(R Z6830 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,Z4476,(R (R Z7848 u44 44) u118 118),Z710⟩,⟨Z1507,(R (R Z5257 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u113 Z2569 113),(R (R Z6094 u70 70) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),(R (R Z6966 u44 44) u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3593,Z7159,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1049,(R (R Z4914 u76 76) u106 106),Z1049,Z1049⟩,⟨Z1917,(R Z5414 u112 112),Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R Z6444 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,(R Z7395 u118 118),(R u15 Z315 15)⟩,⟨Z1262,(R (R Z5061 u20 20) u84 84),Z1262,Z1262⟩,⟨(R Z2211 u44 44),Z5707,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,(R Z6712 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4198 u20 20) u84 84),(R (R Z7703 u94 94) u118 118),(R u15 Z513 15)⟩,⟨Z1381,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6006,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3177,(R Z6877 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4660 u106 106) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1523,(R (R Z5276 u20 20) u84 84),Z1523,Z1523⟩,⟨(R u113 Z2624 113),Z6138,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3319,(R (R Z6986 u70 70) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7191 u94 94),(R u65 Z117 65)⟩,⟨Z1082,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1082,Z1082⟩,⟨(R Z1998 u40 40),Z5522,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u88 Z2903 88),Z6492,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3847,(R Z7488 u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1290,Z5087,Z1290,Z1290⟩,⟨Z2276,(R (R Z5747 u96 96) u112 112),Z2276,Z2276⟩,⟨(R u127 Z3063 127),(R Z6737 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R (R Z4242 u20 20) u84 84),(R Z7774 u118 118),Z579⟩,⟨Z1407,(R (R Z5220 u20 20) u84 84),Z1407,Z1407⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6038 u70 70),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3215,(R Z6897 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z763 15),(R Z4737 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5304 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u20 20),Z6212,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3397,(R (R Z7014 u70 70) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3682,Z7237,(R Z189 u76 76)⟩,⟨Z1148,(R (R Z4972 u76 76) u106 106),Z1148,Z1148⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5562 u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u113 Z2952 113),(R Z6584 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R Z7621 u118 118),(R u65 Z434 65)⟩,⟨Z1306,(R Z5131 u106 106),Z1306,Z1306⟩,⟨Z2338,(R Z5822 u106 106),Z2338,Z2338⟩,⟨Z3109,(R Z6777 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z658 79),Z4340,(R Z7813 u118 118),(R u79 Z658 79)⟩,⟨Z1473,(R (R Z5237 u20 20) u84 84),Z1473,Z1473⟩,⟨(R u113 Z2534 113),(R Z6067 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),(R Z6923 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z864,(R (R Z4778 u20 20) u84 84),Z864,Z864⟩,⟨Z1799,Z5337,Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z7040,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,(R Z7116 u118 118),(R u65 Z28 65)⟩,⟨Z961,(R Z4857 u96 96),Z961,Z961⟩,⟨(R u104 Z1862 104),(R Z5378 u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2814 63),Z6414,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z256 38),Z3760,(R Z7292 u118 118),(R u38 Z256 38)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5014 u76 76) u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2134 u106 106),(R (R Z5656 u96 96) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2995,(R (R Z6683 u44 44) u118 118),Z2995,Z2995⟩⟩,⟨⟨Z482,(R (R Z4108 u76 76) u112 112),(R Z7673 u44 44),Z482⟩,⟨Z1341,(R Z5179 u112 112),Z1341,Z1341⟩,⟨(R u38 Z2359 38),Z5960,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3138 63),(R Z6836 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4504,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1511,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1511,Z1511⟩,⟨Z2594,(R Z6099 u70 70),Z2594,Z2594⟩,⟨(R u63 Z3269 63),(R Z6970 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R Z7163 u44 44),(R u65 Z63 65)⟩,⟨Z1057,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1057,Z1057⟩,⟨(R Z1922 u102 102),(R Z5456 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z6452 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R Z7423 u94 94),(R u79 Z331 79)⟩,⟨Z1268,(R (R Z5067 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2218,(R Z5715 u96 96),Z2218,Z2218⟩,⟨(R u63 Z3031 63),(R Z6718 u70 70),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4208 u20 20) u84 84),(R Z7719 u94 94),(R u15 Z524 15)⟩,⟨Z1389,(R (R Z5205 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨Z3188,(R Z6881 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z748 79),(R Z4680 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5291 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6162 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7200 u118 118),(R u65 Z128 65)⟩,⟨Z1086,(R Z4940 u76 76),Z1086,Z1086⟩,⟨(R u104 Z2004 104),(R Z5532 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2914 49),(R Z6504 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3858,(R Z7576 u118 118),(R u104 Z386 104)⟩,⟨Z1294,Z5103,Z1294,Z1294⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5751 u96 96),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3086,Z6745,Z3086,Z3086⟩⟩,⟨⟨Z618,(R (R Z4249 u20 20) u84 84),(R (R Z7789 u44 44) u118 118),Z618⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z5224 u20 20) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2517 49),(R Z6043 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6901 u70 70),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4747 u76 76) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R (R (R Z5309 u20 20) u84 84) u112 112),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2687,(R Z6228 u118 118),Z2687,Z2687⟩,⟨Z3418,(R (R Z7025 u70 70) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3699,(R (R Z7246 u94 94) u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R Z4976 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,(R Z5569 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z6596 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R (R Z7625 u44 44) u118 118),(R u65 Z446 65)⟩,⟨Z1316,(R Z5138 u96 96),Z1316,Z1316⟩,⟨Z2342,(R (R Z5847 u106 106) u112 112),Z2342,Z2342⟩,⟨Z3113,(R Z6791 u118 118),Z3113,Z3113⟩⟩,⟨⟨Z671,(R Z4356 u112 112),(R Z7833 u44 44),Z671⟩,⟨Z1493,(R (R (R Z5243 u20 20) u84 84) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2539 113),(R Z6078 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3252 127),(R Z6934 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z888 u20 20),Z4787,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1812,(R Z5352 u96 96),Z1812,Z1812⟩,⟨(R u113 Z2744 113),(R Z6307 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,(R Z7048 u44 44),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R Z7071 u94 94),(R u1 Z9 1)⟩,⟨(R Z911 u84 84),Z4798,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1818,Z5362,Z1818,Z1818⟩,⟨(R u38 Z2763 38),(R Z6342 u118 118),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3718,Z7264,(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),(R (R Z4987 u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,(R Z5598 u96 96),Z2102,Z2102⟩,⟨Z2971,(R Z6623 u118 118),Z2971,Z2971⟩⟩,⟨⟨Z455,Z4000,(R (R Z7638 u44 44) u94 94),Z455⟩,⟨Z1324,(R Z5147 u96 96),Z1324,Z1324⟩,⟨Z2348,Z5868,Z2348,Z2348⟩,⟨Z3118,Z6817,Z3118,Z3118⟩⟩,⟨⟨Z691,(R Z4444 u106 106),Z7839,Z691⟩,⟨Z1499,(R (R Z5248 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R (R Z6084 u44 44) u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3257 127),(R Z6943 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R (R Z7126 u94 94) u118 118),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z4894 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1874 38),Z5396,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2834 127),Z6428,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z267 38),Z3765,(R (R Z7351 u94 94) u118 118),(R u38 Z267 38)⟩,⟨Z1247,(R (R Z5041 u76 76) u106 106),Z1247,Z1247⟩,⟨(R u34 Z2145 34),Z5671,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3009,(R Z6696 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z502,(R Z4146 u96 96),(R Z7681 u44 44),Z502⟩,⟨Z1366,(R (R Z5193 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2364,Z5982,Z2364,Z2364⟩,⟨(R u127 Z3154 127),Z6855,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4572,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1516,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1516,Z1516⟩,⟨(R u49 Z2606 49),Z6118,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3274 63),(R (R Z6977 u44 44) u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7168 u118 118),(R u1 Z89 1)⟩,⟨Z1070,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1070,Z1070⟩,⟨(R u38 Z1932 38),Z5509,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6472,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3827,Z7458,(R u79 Z343 79)⟩,⟨Z1282,Z5074,Z1282,Z1282⟩,⟨Z2230,(R (R Z5732 u96 96) u106 106),Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R Z6725 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4224 u20 20) u84 84),(R (R Z7724 u44 44) u94 94),(R u79 Z556 79)⟩,⟨Z1395,(R (R Z5210 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6028,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,(R Z6886 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z753 79),(R Z4712 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2655,Z6172,Z2655,Z2655⟩,⟨Z3351,(R Z7006 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z146,Z3651,Z7226,Z146⟩,⟨(R Z1099 u24 24),(R Z4950 u76 76),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2029,(R Z5539 u96 96),Z2029,Z2029⟩,⟨(R u49 Z2930 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z3866,(R Z7585 u94 94),Z406⟩,⟨Z1299,Z5112,Z1299,Z1299⟩,⟨Z2319,(R Z5775 u112 112),Z2319,Z2319⟩,⟨Z3099,Z6752,Z3099,Z3099⟩⟩,⟨⟨Z643,Z4284,Z7795,Z643⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5230 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2527 113),(R Z6054 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R Z6909 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4764 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u33 33),Z5327,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2697 u84 84),Z6260,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3452,(R (R Z7030 u44 44) u70 70),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7101,(R u65 Z20 65)⟩,⟨Z915,Z4825,Z915,Z915⟩,⟨(R u34 Z1834 34),(R (R Z5369 u96 96) u112 112),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u38 Z2769 38),Z6348,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7278 u44 44),(R u65 Z232 65)⟩,⟨Z1181,(R Z5001 u76 76),Z1181,Z1181⟩,⟨(R Z2108 u33 33),(R Z5606 u96 96),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2984,(R Z6656 u44 44),Z2984,Z2984⟩⟩,⟨⟨Z463,(R Z4036 u112 112),(R Z7642 u94 94),Z463⟩,⟨Z1334,(R Z5168 u112 112),Z1334,Z1334⟩,⟨Z2352,(R Z5879 u70 70),Z2352,Z2352⟩,⟨Z3122,Z6826,Z3122,Z3122⟩⟩,⟨⟨Z696,Z4460,(R Z7845 u44 44),Z696⟩,⟨Z1504,(R (R (R Z5254 u20 20) u84 84) u112 112),Z1504,Z1504⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6090 u70 70),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3261 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3579,(R Z7143 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1044,(R Z4908 u76 76),Z1044,Z1044⟩,⟨Z1911,(R Z5404 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z6441 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3773,(R Z7375 u118 118),(R u15 Z305 15)⟩,⟨Z1257,(R (R Z5058 u20 20) u84 84),Z1257,Z1257⟩,⟨(R u34 Z2156 34),(R Z5698 u112 112),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3015 u106 106),(R Z6704 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4192 u20 20) u84 84),(R Z7687 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨Z1375,(R (R (R Z5197 u20 20) u84 84) u96 96),Z1375,Z1375⟩,⟨(R u38 Z2368 38),Z5996,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3165 127),(R Z6874 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4633 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,(R (R (R Z5273 u20 20) u84 84) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2621 113),(R Z6126 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6981 u70 70),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z7183 u44 44),(R u1 Z104 1)⟩,⟨Z1075,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1075,Z1075⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5519,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u88 Z2892 88),Z6482,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z353,Z3832,(R (R Z7481 u44 44) u118 118),Z353⟩,⟨Z1287,Z5080,Z1287,Z1287⟩,⟨Z2238,(R (R Z5736 u96 96) u106 106),Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z568,(R (R Z4236 u20 20) u84 84),(R Z7729 u94 94),Z568⟩,⟨Z1401,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1401,Z1401⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6034 u70 70),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3201,(R Z6893 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z760 15),(R Z4733 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1629,(R (R Z5301 u20 20) u84 84),Z1629,Z1629⟩,⟨(R Z2670 u20 20),Z6188,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3375,(R (R Z7011 u44 44) u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3670,(R Z7233 u44 44),(R Z165 u20 20)⟩,⟨Z1129,(R Z4966 u76 76),Z1129,Z1129⟩,⟨(R u104 Z2075 104),Z5550,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2943 113),(R Z6532 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3876,(R Z7603 u118 118),(R u1 Z423 1)⟩,⟨Z1303,(R Z5127 u96 96),Z1303,Z1303⟩,⟨Z2329,Z5787,Z2329,Z2329⟩,⟨Z3106,(R Z6762 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z648 79),Z4304,(R Z7809 u44 44),(R u79 Z648 79)⟩,⟨Z1456,(R (R Z5234 u20 20) u84 84),Z1456,Z1456⟩,⟨(R u113 Z2531 113),(R (R Z6059 u70 70) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),(R (R Z6915 u70 70) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4772 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1791 u33 33),(R Z5333 u106 106),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2701 49),(R Z6286 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3463,(R (R Z7034 u70 70) u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R Z7107 u94 94),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z4848,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1852,(R Z5375 u106 106),Z1852,Z1852⟩,⟨Z2806,(R Z6407 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R Z7286 u44 44),(R u65 Z239 65)⟩,⟨(R u88 Z1224 88),(R (R Z5009 u76 76) u96 96),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2130 u106 106),Z5650,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2990,Z6670,Z2990,Z2990⟩⟩,⟨⟨Z478,(R Z4076 u76 76),Z7659,Z478⟩,⟨Z1338,(R Z5175 u106 106),Z1338,Z1338⟩,⟨(R u38 Z2356 38),(R Z5955 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3128 63),(R Z6833 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4484,(R Z7849 u118 118),(R (R Z718 u70 70) u94 94)⟩,⟨Z1508,(R (R (R Z5258 u20 20) u84 84) u96 96),Z1508,Z1508⟩,⟨(R u113 Z2571 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3266 63),(R Z6967 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z7160,(R u1 Z43 1)⟩,⟨Z1051,(R (R Z4917 u76 76) u112 112),Z1051,Z1051⟩,⟨(R Z1918 u102 102),Z5417,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6446,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3799,(R Z7412 u94 94),(R u15 Z318 15)⟩,⟨Z1264,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1264,Z1264⟩,⟨(R Z2212 u44 44),(R (R Z5710 u96 96) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6713 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4200 u20 20) u84 84),(R Z7708 u94 94),(R u15 Z517 15)⟩,⟨Z1382,(R (R Z5202 u20 20) u84 84),Z1382,Z1382⟩,⟨(R (R Z2397 u106 106) u112 112),Z6008,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3182,Z6878,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z745 79),(R Z4664 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1525,(R (R Z5286 u20 20) u84 84),Z1525,Z1525⟩,⟨(R u113 Z2632 113),Z6146,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z7193,(R u65 Z118 65)⟩,⟨Z1083,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1083,Z1083⟩,⟨(R Z1999 u40 40),(R Z5525 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6499 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3848,(R Z7567 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1291,Z5088,Z1291,Z1291⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5748 u96 96) u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3071,Z6742,Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4244 u20 20) u84 84),(R Z7785 u118 118),(R Z587 u44 44)⟩,⟨Z1410,(R (R Z5221 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u49 Z2509 49),(R Z6039 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3224 u118 118),(R Z6898 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4738 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5305 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,(R Z6216 u44 44),Z2678,Z2678⟩,⟨Z3410,(R Z7015 u70 70),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3684,(R Z7240 u94 94),(R Z190 u84 84)⟩,⟨(R Z1150 u24 24),(R Z4973 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5566 u106 106),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2953 113),Z6590,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,Z7622,(R u65 Z437 65)⟩,⟨Z1307,(R Z5134 u112 112),Z1307,Z1307⟩,⟨Z2339,(R Z5828 u112 112),Z2339,Z2339⟩,⟨Z3110,(R Z6782 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z659 79),(R Z4344 u106 106),Z7814,(R u79 Z659 79)⟩,⟨Z1490,(R (R Z5239 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z6068 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3249 127),(R (R Z6927 u44 44) u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z4780 u20 20) u84 84) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1800,Z5339,Z1800,Z1800⟩,⟨(R u113 Z2738 113),Z6298,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,Z7041,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3557,Z7117,(R u65 Z29 65)⟩,⟨Z963,(R Z4858 u96 96),Z963,Z963⟩,⟨(R u104 Z1863 104),Z5379,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2815 63),Z6415,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3761,Z7298,Z261⟩,⟨(R (R u88 Z1232 88) u96 96),(R (R Z5017 u76 76) u112 112),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2135,(R (R Z5659 u96 96) u112 112),Z2135,Z2135⟩,⟨Z2998,(R (R Z6684 u44 44) u118 118),Z2998,Z2998⟩⟩,⟨⟨Z483,(R Z4112 u76 76),(R Z7676 u118 118),Z483⟩,⟨Z1343,(R Z5183 u112 112),Z1343,Z1343⟩,⟨Z2360,Z5964,Z2360,Z2360⟩,⟨(R u63 Z3140 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4508,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1512,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1512,Z1512⟩,⟨(R u49 Z2595 49),(R Z6100 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3270 63),(R (R Z6971 u70 70) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3603,(R Z7164 u44 44),(R u65 Z64 65)⟩,⟨Z1058,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1058,Z1058⟩,⟨Z1923,(R (R Z5457 u96 96) u106 106),Z1923,Z1923⟩,⟨Z2870,Z6458,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z334 79),Z3814,(R Z7429 u44 44),(R u79 Z334 79)⟩,⟨Z1273,(R (R (R Z5069 u20 20) u84 84) u112 112),Z1273,Z1273⟩,⟨Z2219,(R Z5716 u96 96),Z2219,Z2219⟩,⟨(R u63 Z3035 63),(R Z6719 u70 70),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4209 u20 20) u84 84) u96 96),(R Z7720 u94 94),(R u15 Z531 15)⟩,⟨Z1390,(R (R Z5206 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3190,Z6882,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z749 79),Z4684,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6163 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,(R (R Z6991 u70 70) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z7215,(R u65 Z129 65)⟩,⟨Z1093,(R (R Z4941 u76 76) u96 96),Z1093,Z1093⟩,⟨(R u104 Z2006 104),(R Z5534 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2917 49),(R Z6512 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3860,Z7577,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1295,(R Z5104 u96 96),Z1295,Z1295⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5752 u96 96),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3089,(R Z6746 u118 118),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4250 u20 20) u84 84),(R Z7790 u44 44),(R u15 Z621 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5225 u20 20) u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6044 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6902 u70 70),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4749 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 (R u34 Z1730 34) 38),(R (R Z5310 u20 20) u84 84),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨Z2690,Z6232,Z2690,Z2690⟩,⟨Z3420,(R Z7026 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z194,Z3703,(R Z7247 u94 94),Z194⟩,⟨Z1155,(R Z4977 u76 76),Z1155,Z1155⟩,⟨Z2089,(R Z5571 u106 106),Z2089,Z2089⟩,⟨Z2961,Z6598,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R Z7626 u44 44),(R u65 Z447 65)⟩,⟨Z1317,(R Z5140 u96 96),Z1317,Z1317⟩,⟨Z2343,(R (R Z5849 u106 106) u112 112),Z2343,Z2343⟩,⟨Z3114,Z6806,Z3114,Z3114⟩⟩,⟨⟨Z683,Z4360,(R Z7834 u44 44),Z683⟩,⟨(R Z1494 u94 94),(R (R Z5244 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2540 113),(R Z6079 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3253 127),(R (R Z6935 u70 70) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z889,(R Z4788 u96 96),Z889,Z889⟩,⟨Z1813,Z5353,Z1813,Z1813⟩,⟨(R u113 Z2745 113),(R Z6308 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,Z7049,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R Z7080 u118 118),(R u1 Z12 1)⟩,⟨(R Z912 u84 84),Z4799,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u34 Z1821 34),(R Z5363 u96 96),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u38 Z2765 38),(R Z6343 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,(R Z7267 u44 44),(R u1 Z207 1)⟩,⟨(R u88 Z1162 88),(R Z4988 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2104 u33 33),(R (R Z5601 u96 96) u106 106),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2977,(R Z6624 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z459,Z4004,(R Z7639 u94 94),Z459⟩,⟨Z1328,(R Z5153 u112 112),Z1328,Z1328⟩,⟨Z2349,(R Z5869 u112 112),Z2349,Z2349⟩,⟨Z3119,(R Z6818 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z693,Z4448,(R Z7842 u118 118),Z693⟩,⟨Z1501,(R (R Z5250 u20 20) u84 84),Z1501,Z1501⟩,⟨(R u49 Z2546 49),(R Z6086 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3258 127),(R (R Z6944 u70 70) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7127 u94 94),(R u1 Z36 1)⟩,⟨Z969,(R (R (R Z4904 u20 20) u76 76) u84 84),Z969,Z969⟩,⟨(R u38 Z1879 38),(R (R Z5399 u106 106) u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2837 127),(R Z6431 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z268,Z3767,(R Z7365 u44 44),Z268⟩,⟨Z1248,(R (R Z5052 u76 76) u112 112),Z1248,Z1248⟩,⟨Z2146,Z5686,Z2146,Z2146⟩,⟨(R Z3012 u106 106),Z6698,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4173 u112 112),(R Z7683 u118 118),(R Z506 u76 76)⟩,⟨Z1369,(R (R Z5194 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u38 Z2365 38),Z5984,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3162 127),(R Z6861 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4624 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1517,(R (R Z5269 u20 20) u84 84),Z1517,Z1517⟩,⟨(R u49 Z2607 49),Z6120,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3291 127),(R Z6978 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z7169,(R u1 Z90 1)⟩,⟨Z1071,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1071,Z1071⟩,⟨(R u38 Z1934 38),(R Z5510 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6474 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,(R Z7459 u118 118),(R u79 Z344 79)⟩,⟨Z1283,Z5076,Z1283,Z1283⟩,⟨Z2235,(R (R Z5733 u96 96) u106 106),Z2235,Z2235⟩,⟨(R u127 Z3050 127),(R (R Z6726 u44 44) u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R (R (R Z7725 u44 44) u94 94) u118 118),(R u79 Z557 79)⟩,⟨Z1397,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6030 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,(R Z6888 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z755 79),(R Z4716 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5298 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,Z6182,Z2658,Z2658⟩,⟨Z3352,(R (R Z7007 u70 70) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z152,Z3661,(R Z7227 u94 94),Z152⟩,⟨(R Z1100 u24 24),(R Z4951 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 Z2062 104),(R Z5540 u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2932 49),(R (R Z6527 u94 94) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R (R Z7586 u94 94) u118 118),(R u1 Z411 1)⟩,⟨Z1300,Z5114,Z1300,Z1300⟩,⟨Z2326,(R Z5779 u112 112),Z2326,Z2326⟩,⟨Z3100,Z6755,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z645 79),Z4296,(R Z7796 u118 118),(R u79 Z645 79)⟩,⟨Z1447,(R (R (R Z5231 u20 20) u84 84) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6055 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R (R Z6912 u44 44) u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4768 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u33 33),Z5328,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2698 u84 84),Z6264,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3456,(R Z7031 u70 70),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z7102 u44 44),(R u65 Z21 65)⟩,⟨Z917,(R Z4827 u96 96),Z917,Z917⟩,⟨(R u104 Z1849 104),(R Z5370 u96 96),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u38 Z2772 38),Z6402,(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z7279,(R u65 Z233 65)⟩,⟨(R u88 Z1211 88),(R (R Z5004 u76 76) u96 96),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2109 u33 33),(R Z5613 u112 112),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2987,Z6662,Z2987,Z2987⟩⟩,⟨⟨Z471,Z4040,(R Z7655 u44 44),Z471⟩,⟨(R Z1335 u94 94),Z5170,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2353 38),Z5890,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3123,(R Z6827 u118 118),Z3123,Z3123⟩⟩,⟨⟨Z697,Z4468,(R (R Z7846 u44 44) u118 118),Z697⟩,⟨Z1505,(R (R Z5255 u20 20) u84 84),Z1505,Z1505⟩,⟨(R u49 Z2550 49),(R Z6091 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3263 127),(R Z6962 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7150 u118 118),(R u1 Z40 1)⟩,⟨Z1045,(R (R Z4910 u76 76) u96 96),Z1045,Z1045⟩,⟨Z1912,(R Z5412 u112 112),Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z6442 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,(R Z7388 u44 44),(R u15 Z308 15)⟩,⟨Z1259,(R (R Z5059 u20 20) u84 84),Z1259,Z1259⟩,⟨(R Z2159 u44 44),Z5701,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3016 u106 106),(R Z6710 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4194 u20 20) u84 84),(R (R Z7700 u44 44) u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1376,(R (R Z5198 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2384,Z5998,Z2384,Z2384⟩,⟨(R u127 Z3166 127),(R Z6875 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4636 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1521,(R (R Z5274 u20 20) u84 84),Z1521,Z1521⟩,⟨(R u113 Z2622 113),(R Z6128 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,(R (R Z6983 u70 70) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7186 u118 118),(R u65 Z115 65)⟩,⟨Z1076,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),Z1076,Z1076⟩,⟨(R (R u38 Z1948 38) u40 40),Z5520,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6486 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z354,Z3837,(R Z7484 u118 118),Z354⟩,⟨Z1288,(R Z5081 u106 106),Z1288,Z1288⟩,⟨Z2240,(R (R Z5737 u96 96) u106 106),Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R Z6730 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z576,(R (R (R Z4238 u20 20) u84 84) u112 112),(R (R Z7730 u94 94) u118 118),Z576⟩,⟨Z1404,(R (R Z5216 u20 20) u84 84),Z1404,Z1404⟩,⟨(R Z2477 u44 44),(R Z6035 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3203,(R Z6895 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1630 u24 24),(R (R Z5302 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u20 20),(R Z6192 u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3392,(R Z7012 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3672,Z7234,(R Z167 u20 20)⟩,⟨Z1141,(R Z4967 u76 76),Z1141,Z1141⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5559 u106 106),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u113 Z2946 113),Z6572,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3878,(R Z7610 u118 118),(R u1 Z426 1)⟩,⟨Z1304,Z5128,Z1304,Z1304⟩,⟨Z2330,Z5788,Z2330,Z2330⟩,⟨Z3107,Z6763,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z656 79),Z4320,(R (R Z7810 u44 44) u118 118),(R u79 Z656 79)⟩,⟨Z1470,(R (R Z5235 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3245 63),(R Z6920 u70 70),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4773 u20 20) u84 84) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1796,Z5335,Z1796,Z1796⟩,⟨(R u49 Z2706 49),(R Z6287 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R Z7035 u70 70),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7112,(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R (R Z4852 u96 96) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1853,Z5376,Z1853,Z1853⟩,⟨(R u63 Z2808 63),(R Z6408 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z244 u70 70),Z3758,(R Z7288 u118 118),(R Z244 u70 70)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R Z5010 u76 76) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R Z2131 u106 106),(R Z5653 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2991,Z6672,Z2991,Z2991⟩⟩,⟨⟨Z480,(R Z4092 u76 76),Z7663,Z480⟩,⟨(R Z1339 u94 94),(R Z5176 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u38 Z2357 38),(R Z5956 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3136 63),(R (R Z6834 u44 44) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4492,(R Z7851 u118 118),(R Z719 u70 70)⟩,⟨Z1509,(R (R (R Z5260 u20 20) u84 84) u96 96),Z1509,Z1509⟩,⟨(R u113 Z2576 113),(R (R Z6096 u70 70) u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3267 63),(R Z6968 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3596,(R Z7161 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1052,(R Z4919 u76 76),Z1052,Z1052⟩,⟨(R Z1919 u102 102),(R Z5420 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,Z6448,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3800,Z7420,(R u15 Z320 15)⟩,⟨Z1265,(R (R Z5063 u20 20) u84 84),Z1265,Z1265⟩,⟨(R Z2214 u44 44),(R (R Z5713 u96 96) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6714 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4204 u20 20) u84 84),(R (R Z7710 u94 94) u118 118),(R u15 Z518 15)⟩,⟨Z1387,(R (R Z5203 u20 20) u84 84),Z1387,Z1387⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6012 u44 44),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3184,(R Z6879 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z746 79),(R Z4672 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1526,(R (R (R Z5288 u20 20) u84 84) u112 112),Z1526,Z1526⟩,⟨(R u113 Z2633 113),(R Z6152 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3323,(R (R Z6988 u70 70) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7197 u44 44),(R u65 Z126 65)⟩,⟨Z1084,(R Z4938 u76 76),Z1084,Z1084⟩,⟨(R Z2001 u40 40),(R Z5528 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6500 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3849,Z7569,(R (R Z378 u24 24) u40 40)⟩,⟨Z1292,(R Z5091 u96 96),Z1292,Z1292⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5749 u96 96) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3080,(R Z6743 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4246 u20 20) u84 84),(R Z7787 u44 44),(R Z588 u44 44)⟩,⟨Z1413,(R (R Z5222 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u49 Z2511 49),(R Z6040 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6899 u70 70) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4740 u76 76) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5307 u20 20) u84 84) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,Z6222,Z2681,Z2681⟩,⟨Z3412,(R (R Z7022 u44 44) u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3686,(R (R Z7243 u44 44) u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),(R Z4974 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5567 u106 106),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u113 Z2955 113),(R Z6594 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z7623 u44 44),(R u65 Z440 65)⟩,⟨Z1308,Z5136,Z1308,Z1308⟩,⟨Z2340,(R Z5842 u106 106),Z2340,Z2340⟩,⟨Z3111,Z6784,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z660 79),Z4348,(R Z7815 u118 118),(R u79 Z660 79)⟩,⟨Z1491,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R Z6070 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4782 u20 20) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1808,(R Z5341 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z6302,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,(R Z7042 u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3559,(R Z7120 u94 94),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z4885 u106 106) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1868 u98 98),Z5381,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u63 Z2823 63),Z6416,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u38 Z262 38),Z3762,(R Z7305 u118 118),(R u38 Z262 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5029 u76 76) u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u34 Z2141 34),(R Z5660 u96 96),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3002,(R Z6688 u44 44),Z3002,Z3002⟩⟩,⟨⟨Z484,(R (R Z4121 u20 20) u84 84),Z7677,Z484⟩,⟨Z1355,Z5186,Z1355,Z1355⟩,⟨Z2361,Z5968,Z2361,Z2361⟩,⟨(R u127 Z3151 127),(R Z6851 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4512,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1513,(R (R (R (R Z5264 u20 20) u84 84) u96 96) u112 112),Z1513,Z1513⟩,⟨(R u49 Z2596 49),Z6104,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3271 63),(R Z6973 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3604,(R (R Z7165 u44 44) u118 118),(R u65 Z69 65)⟩,⟨Z1059,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1059,Z1059⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5469 u112 112),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R Z2880 u40 40),Z6460,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3820,(R Z7432 u118 118),(R u79 Z335 79)⟩,⟨Z1274,(R (R Z5070 u20 20) u84 84),Z1274,Z1274⟩,⟨Z2223,(R (R Z5725 u96 96) u106 106),Z2223,Z2223⟩,⟨(R u63 Z3036 63),(R (R Z6720 u70 70) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4210 u20 20) u84 84) u96 96),(R (R Z7721 u94 94) u118 118),(R u79 Z550 79)⟩,⟨Z1392,(R (R Z5207 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6023 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3192,(R Z6883 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z750 79),(R Z4696 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R Z6164 u118 118),Z2645,Z2645⟩,⟨Z3327,(R Z7001 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7216 u94 94),(R u65 Z130 65)⟩,⟨Z1094,(R Z4942 u76 76),Z1094,Z1094⟩,⟨(R u104 Z2007 104),(R (R Z5535 u96 96) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),(R (R Z6515 u44 44) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3861,(R Z7579 u94 94),(R u104 Z397 104)⟩,⟨Z1296,Z5105,Z1296,Z1296⟩,⟨Z2295,(R (R Z5770 u106 106) u112 112),Z2295,Z2295⟩,⟨(R Z3092 u44 44),Z6747,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4252 u20 20) u84 84),Z7791,(R u15 Z622 15)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5227 u20 20) u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6050 u70 70),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3232 63),(R Z6905 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4751 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5311 u20 20) u84 84),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2694,Z6244,Z2694,Z2694⟩,⟨Z3434,(R (R Z7027 u44 44) u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3706,(R Z7260 u44 44),(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),(R Z4978 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2090,(R Z5581 u112 112),Z2090,Z2090⟩,⟨Z2965,Z6600,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3982 u20 20) u84 84),(R Z7628 u118 118),(R u65 Z449 65)⟩,⟨Z1318,(R (R Z5141 u96 96) u106 106),Z1318,Z1318⟩,⟨Z2344,(R Z5851 u106 106),Z2344,Z2344⟩,⟨Z3115,(R Z6807 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z688,Z4376,(R (R Z7835 u44 44) u118 118),Z688⟩,⟨(R Z1495 u94 94),(R (R Z5245 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2542 49),(R Z6080 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R Z6937 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z907,(R Z4792 u106 106),Z907,Z907⟩,⟨Z1814,Z5355,Z1814,Z1814⟩,⟨(R Z2750 u118 118),Z6316,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3498,Z7052,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3521,Z7095,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z913 u84 84),Z4814,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u34 Z1822 34),(R Z5365 u96 96),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u38 Z2767 38),(R Z6344 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3722,Z7268,(R u1 Z211 1)⟩,⟨(R u88 Z1165 88),(R Z4989 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2105 u33 33),(R (R Z5604 u96 96) u112 112),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2978,Z6626,Z2978,Z2978⟩⟩,⟨⟨Z460,Z4028,(R Z7640 u94 94),Z460⟩,⟨Z1329,Z5156,Z1329,Z1329⟩,⟨(R u38 Z2350 38),(R Z5870 u112 112),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3120,Z6820,Z3120,Z3120⟩⟩,⟨⟨Z694,Z4452,(R Z7843 u44 44),Z694⟩,⟨Z1502,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1502,Z1502⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6087 u70 70),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3259 127),(R Z6945 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7140 u44 44),(R u1 Z37 1)⟩,⟨Z1023,(R Z4906 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1880 38),(R Z5400 u106 106),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2840 127),(R Z6432 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3769,(R Z7368 u118 118),Z300⟩,⟨Z1254,(R Z5054 u76 76),Z1254,Z1254⟩,⟨(R u34 Z2153 34),(R Z5691 u106 106),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3013,(R Z6702 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4188,Z7684,(R (R Z507 u76 76) u106 106)⟩,⟨Z1370,(R (R Z5195 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u38 Z2366 38),(R Z5988 u94 94),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3163 127),(R Z6872 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4628,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1518,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1518,Z1518⟩,⟨(R u49 Z2608 49),Z6122,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3292 127),(R Z6979 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R Z7170 u118 118),(R u1 Z91 1)⟩,⟨Z1072,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z1072,Z1072⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5514 u106 106),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6476 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R Z7466 u118 118),(R u79 Z346 79)⟩,⟨Z1285,(R Z5077 u96 96),Z1285,Z1285⟩,⟨Z2236,(R (R (R Z5734 u96 96) u106 106) u112 112),Z2236,Z2236⟩,⟨(R u127 Z3051 127),(R Z6727 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4229 u20 20) u84 84),(R (R Z7726 u44 44) u94 94),(R Z562 u76 76)⟩,⟨Z1398,(R (R Z5212 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6031 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,(R Z6889 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z757 79),(R Z4720 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z5299 u20 20) u84 84) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2664,Z6184,Z2664,Z2664⟩,⟨Z3357,(R Z7008 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3666,Z7229,Z159⟩,⟨(R u88 Z1103 88),(R Z4952 u76 76),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u104 Z2063 104),(R Z5541 u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2935,(R (R Z6528 u94 94) u118 118),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R Z7587 u94 94),(R u1 Z414 1)⟩,⟨Z1301,(R Z5116 u96 96),Z1301,Z1301⟩,⟨Z2327,(R Z5783 u112 112),Z2327,Z2327⟩,⟨Z3101,(R Z6759 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z646 79),(R Z4298 u112 112),Z7804,(R u79 Z646 79)⟩,⟨Z1452,(R (R Z5232 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R Z6056 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),(R Z6913 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4770 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u33 33),(R Z5329 u96 96),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2699 u84 84),Z6272,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3458,(R (R Z7032 u70 70) u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R Z7105 u118 118),(R u65 Z22 65)⟩,⟨Z934,Z4836,Z934,Z934⟩,⟨(R u104 Z1850 104),(R Z5371 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u38 Z2773 38),Z6404,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3738,(R Z7284 u44 44),(R u65 Z237 65)⟩,⟨(R u88 Z1212 88),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2121,Z5615,Z2121,Z2121⟩,⟨Z2988,(R Z6667 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z472,(R (R (R Z4056 u20 20) u76 76) u84 84),Z7657,Z472⟩,⟨(R Z1336 u94 94),(R Z5173 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2354,Z5918,Z2354,Z2354⟩,⟨Z3124,Z6828,Z3124,Z3124⟩⟩,⟨⟨Z704,(R Z4470 u96 96),(R Z7847 u44 44),Z704⟩,⟨Z1506,(R (R Z5256 u20 20) u84 84),Z1506,Z1506⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6092 u70 70),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3264,(R Z6963 u70 70),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7158 u44 44),(R u1 Z41 1)⟩,⟨Z1048,(R Z4913 u76 76),Z1048,Z1048⟩,⟨Z1913,(R Z5413 u112 112),Z1913,Z1913⟩,⟨(R u127 Z2849 127),(R Z6443 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,(R (R Z7390 u44 44) u118 118),(R u15 Z309 15)⟩,⟨Z1260,(R (R Z5060 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2189,(R Z5704 u112 112),Z2189,Z2189⟩,⟨(R Z3017 u106 106),(R Z6711 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z512,(R (R Z4196 u20 20) u84 84),(R Z7702 u94 94),Z512⟩,⟨Z1377,(R (R Z5200 u20 20) u84 84),Z1377,Z1377⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6000,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3175,(R (R Z6876 u44 44) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),(R Z4656 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1522,(R (R Z5275 u20 20) u84 84),Z1522,Z1522⟩,⟨(R u113 Z2623 113),Z6136,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,(R (R Z6984 u70 70) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7190,(R u65 Z116 65)⟩,⟨Z1081,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1081,Z1081⟩,⟨Z1977,(R Z5521 u96 96),Z1977,Z1977⟩,⟨(R u104 Z2902 104),Z6490,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3842,(R Z7486 u118 118),(R Z375 u40 40)⟩,⟨Z1289,(R Z5084 u112 112),Z1289,Z1289⟩,⟨Z2241,(R Z5744 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6731,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z577,(R (R (R Z4240 u20 20) u84 84) u112 112),(R (R Z7732 u94 94) u118 118),Z577⟩,⟨Z1406,(R (R (R Z5218 u20 20) u84 84) u112 112),Z1406,Z1406⟩,⟨(R Z2478 u40 40),(R Z6036 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3209,(R (R Z6896 u44 44) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z762 15),(R Z4735 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5303 u20 20) u84 84) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2672 u20 20),Z6200,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3395,(R Z7013 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3680,(R Z7236 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1142,(R (R Z4968 u76 76) u96 96),Z1142,Z1142⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5561,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u113 Z2947 113),Z6580,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z429,Z3879,(R Z7618 u44 44),Z429⟩,⟨Z1305,Z5130,Z1305,Z1305⟩,⟨Z2331,(R (R Z5819 u106 106) u112 112),Z2331,Z2331⟩,⟨Z3108,(R Z6774 u44 44),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z657 79),Z4324,(R Z7811 u44 44),(R u79 Z657 79)⟩,⟨Z1471,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R Z6066 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3247 63),(R (R Z6921 u70 70) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1797,(R Z5336 u112 112),Z1797,Z1797⟩,⟨(R u49 Z2707 49),(R Z6288 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R (R Z7036 u70 70) u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R Z7113 u44 44),(R u65 Z27 65)⟩,⟨Z960,(R (R Z4855 u96 96) u112 112),Z960,Z960⟩,⟨(R u104 Z1861 104),Z5377,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2811 63),Z6413,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3759,(R Z7290 u118 118),(R u38 Z251 38)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z5011 u76 76) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R Z2133 u106 106),(R Z5655 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,(R (R Z6682 u44 44) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z481,(R Z4104 u76 76),(R Z7665 u118 118),Z481⟩,⟨(R Z1340 u94 94),(R Z5177 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2358,Z5958,Z2358,Z2358⟩,⟨(R u63 Z3137 63),(R Z6835 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4500 u112 112),(R Z7852 u118 118),(R (R Z721 u70 70) u94 94)⟩,⟨Z1510,(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),Z1510,Z1510⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6098 u70 70),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨(R u63 Z3268 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3598,Z7162,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1053,(R (R (R Z4921 u20 20) u76 76) u84 84),Z1053,Z1053⟩,⟨(R Z1920 u102 102),(R Z5454 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,(R Z6450 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3810,(R Z7421 u118 118),(R u79 Z328 79)⟩,⟨Z1267,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1267,Z1267⟩,⟨Z2217,(R Z5714 u96 96),Z2217,Z2217⟩,⟨(R u63 Z3030 63),(R Z6716 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4206 u20 20) u84 84),(R (R Z7718 u44 44) u94 94),(R u15 Z519 15)⟩,⟨Z1388,(R (R (R Z5204 u20 20) u84 84) u112 112),Z1388,Z1388⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6014,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3186,Z6880,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z747 79),Z4676,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1553,(R (R Z5290 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6154,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,(R (R Z6989 u70 70) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7198,(R u65 Z127 65)⟩,⟨Z1085,(R Z4939 u76 76),Z1085,Z1085⟩,⟨(R Z2002 u40 40),Z5531,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,(R Z6503 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3854,(R Z7573 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,Z5102,Z1293,Z1293⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5750 u96 96),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3082,Z6744,Z3082,Z3082⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4248 u20 20) u84 84),(R Z7788 u44 44),(R Z590 u44 44)⟩,⟨Z1424,(R (R Z5223 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u49 Z2515 49),(R Z6042 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6900 u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4744 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R (R (R Z5308 u20 20) u84 84) u112 112),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2684,(R Z6226 u118 118),Z2684,Z2684⟩,⟨Z3417,(R Z7023 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3697,(R Z7244 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),(R (R Z4975 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z5568 u106 106) u112 112),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6595 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R Z7624 u44 44),(R u65 Z441 65)⟩,⟨Z1314,Z5137,Z1314,Z1314⟩,⟨Z2341,(R (R Z5843 u106 106) u112 112),Z2341,Z2341⟩,⟨Z3112,Z6790,Z3112,Z3112⟩⟩,⟨⟨Z669,Z4352,(R Z7817 u118 118),Z669⟩,⟨Z1492,(R (R Z5241 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2538 113),(R Z6071 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),(R Z6933 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4783 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1809,Z5350,Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z6306 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,Z7047,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3560,(R (R Z7123 u44 44) u94 94),(R u65 Z31 65)⟩,⟨(R Z965 u84 84),(R Z4887 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,(R Z5393 u112 112),Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6418,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z263 38),Z3763,(R Z7341 u118 118),(R u38 Z263 38)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R Z5037 u76 76) u106 106),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2143,(R Z5661 u96 96),Z2143,Z2143⟩,⟨Z3004,Z6690,Z3004,Z3004⟩⟩,⟨⟨Z485,(R (R Z4124 u20 20) u84 84),(R Z7679 u44 44),Z485⟩,⟨Z1363,(R Z5189 u112 112),Z1363,Z1363⟩,⟨(R u38 Z2362 38),Z5970,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3152 127),Z6852,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4525 u96 96) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1514,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1514,Z1514⟩,⟨(R u49 Z2597 49),Z6108,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z6974 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3613,(R Z7166 u44 44),(R (R Z87 u70 70) u98 98)⟩,⟨Z1064,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1064,Z1064⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5484 u112 112),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R Z2881 u24 24),Z6462,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,(R (R Z7439 u44 44) u94 94),(R u79 Z340 79)⟩,⟨Z1277,(R (R Z5071 u20 20) u84 84),Z1277,Z1277⟩,⟨Z2224,(R Z5730 u96 96),Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R Z6722 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4212 u20 20) u84 84) u96 96),(R Z7722 u94 94),(R u79 Z551 79)⟩,⟨Z1393,(R (R Z5208 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6024 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R Z6884 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z751 79),Z4700,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6166,Z2647,Z2647⟩,⟨Z3335,(R (R Z7004 u44 44) u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3647,Z7218,Z139⟩,⟨Z1095,(R Z4944 u76 76),Z1095,Z1095⟩,⟨(R u104 Z2009 104),(R Z5537 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),(R (R Z6516 u44 44) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3863,(R (R Z7583 u44 44) u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1297,(R Z5108 u106 106),Z1297,Z1297⟩,⟨Z2314,(R Z5771 u106 106),Z2314,Z2314⟩,⟨(R Z3094 u44 44),Z6749,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),Z4256,(R Z7792 u118 118),(R u15 Z630 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5228 u20 20) u84 84) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2525 113),(R Z6051 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),(R (R Z6906 u70 70) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4754,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1765,(R (R Z5312 u20 20) u84 84),Z1765,Z1765⟩,⟨(R Z2695 u84 84),Z6248,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3437,(R (R Z7028 u44 44) u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3710,Z7262,(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R (R Z4980 u76 76) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2093,(R Z5583 u112 112),Z2093,Z2093⟩,⟨Z2966,Z6618,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3984 u20 20) u84 84),(R Z7630 u118 118),(R u65 Z450 65)⟩,⟨Z1322,(R (R Z5144 u96 96) u112 112),Z1322,Z1322⟩,⟨Z2345,(R Z5853 u112 112),Z2345,Z2345⟩,⟨Z3116,(R Z6813 u44 44),Z3116,Z3116⟩⟩,⟨⟨Z689,Z4424,(R Z7836 u44 44),Z689⟩,⟨(R Z1496 u94 94),(R (R Z5246 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),(R (R Z6082 u44 44) u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R Z6940 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z908,(R Z4795 u112 112),Z908,Z908⟩,⟨Z1815,(R Z5356 u106 106),Z1815,Z1815⟩,⟨(R u38 Z2756 38),Z6328,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3500,(R Z7057 u94 94),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33767 ok33767)
