import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s19976 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7379472334386467536924) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 12819300408) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436432397) (lf 12348489776) (lf 5436432397) (lf 5436432397)) (lf 16980599029)) (node (node (lf 900812294115631238) (lf 113261241024556) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 103915460059301) (lf 990866690986606600) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002017000365523092) (lf 134153036005436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162419)) (node (node (lf 1204243) (lf 138551887888456) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 7305649324896429572116) (lf 65424633258023) (lf 65424633258023)) (lf 12986944728738600452128) (lf 94568939094040)) (node (node (lf 88521223348365) (lf 1004413777510744084) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916332482716) (lf 103365099356196) (lf 103916332482716) (lf 103916332482716)) (lf 16846332147) (lf 7822122127965194256400))) (node (node (node (lf 872488965) (lf 774711498374479912) (lf 872488965) (lf 872488965)) (node (lf 31339370061863) (lf 13154902084) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929432590) (lf 111056043720752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056383)) (node (node (lf 1155085) (lf 981880382318608430) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 666609713886167052) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439179) (lf 134154512400466) (lf 121510733439179) (lf 121510733439179)) (lf 3359055)) (node (node (lf 46732801187861) (lf 105012756471820) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 6936804515414115024916) (lf 31339772813337) (lf 31339772813337)) (lf 1990887) (lf 94562496708652)) (node (node (lf 1319055) (lf 909832139095752740) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 909818389160394790) (lf 614467) (lf 614467)) (lf 139104933028083) (lf 8264916043329066860560))) (node (node (node (lf 11074183301) (lf 8264961092519480180776) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 1099000918718709842) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438002440724053245970) (lf 9002902918560800620594) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3178773)) (node (node (lf 702640716170477700) (lf 8043735274921919152174) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 7305676342096147333132) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 68725987057749) (lf 3473761)) (node (node (lf 12282159251) (lf 12818907144) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 747687701318516772) (lf 1531963) (lf 1531963)) (lf 1892519) (lf 138549404860468)) (node (node (lf 6509830173) (lf 945860936517435434) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 107763280150566) (lf 47834058006599) (lf 47834058006599)) (lf 16577880247) (lf 7600959357463881646096))) (node (node (node (lf 1122313) (lf 783720896652492844) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810658) (lf 81372987424776) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158293) (lf 909828285167910968) (lf 64327135158293) (lf 64327135158293)) (lf 3178789)) (node (node (lf 13892968591) (lf 1008923970718318644) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299827) (lf 101164465455116) (lf 64325524299827) (lf 64325524299827)) (lf 1135030266232520916) (lf 3187075)) (node (node (lf 10537361547) (lf 12818939916) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 909817289648767012) (lf 1548349) (lf 1548349)) (lf 1925291) (lf 15033720928)) (node (node (lf 1351717) (lf 1004403883919212594) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 101166478721066) (lf 13490512069) (lf 13490512069)) (lf 8255135803) (lf 1134999473395925016)))) (node (node (node (node (lf 1335429) (lf 10469408796) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 882810542942093372) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241787973) (lf 891816085010481200) (lf 6241787973) (lf 6241787973)) (lf 16980598973)) (node (node (lf 5033271307) (lf 136350985551916) (lf 5033271307) (lf 5033271307)) (node (lf 12684992683) (lf 7231952413996934955016) (lf 12684992683) (lf 12684992683)) (node (lf 135804116164807) (lf 115461874925636) (lf 135804116164807) (lf 135804116164807)) (lf 3277117)) (node (node (lf 10134659219) (lf 136353669906516) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 6936723450620822208532) (lf 101717107859607) (lf 101717107859607)) (lf 15101313244) (lf 774708756574732316)) (node (node (lf 121506572181645) (lf 1098983322371915796) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135011022429847708) (lf 107763145932836) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16577880243) (lf 92368640737296))) (node (node (node (lf 2483134469) (lf 95668786282536) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 13289119814) (lf 26940786647049) (lf 26940786647049)) (node (lf 122059683840142) (lf 120952453726256) (lf 122059683840142) (lf 122059683840142)) (lf 137455464071358)) (node (node (lf 1946296333) (lf 100067235512366) (lf 1946296333) (lf 1946296333)) (node (lf 26941189365801) (lf 6936714439023520940044) (lf 26941189365801) (lf 26941189365801)) (lf 9224371956933029675210) (lf 3162451)) (node (node (lf 83418980840616371656237060) (lf 860268901815189512) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 101165002326036) (lf 66524279136281) (lf 66524279136281)) (lf 1925315) (lf 927836092177694764)) (node (node (lf 1269903) (lf 14966620196) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 1098969576328527910) (lf 1663171) (lf 1663171)) (lf 136355885498580) (lf 954842291477315600))) (node (node (node (lf 2617319431) (lf 113260972589096) (lf 2617319431) (lf 2617319431)) (node (lf 58827831877675) (lf 16376389748) (lf 58827831877675) (lf 58827831877675)) (node (lf 133605361361107) (lf 7231970454783723536440) (lf 133605361361107) (lf 133605361361107)) (lf 3326229)) (node (node (lf 774704907479523460) (lf 1008906378532012084) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213598867) (lf 828739301008605196) (lf 133603213598867) (lf 133603213598867)) (lf 6241820701) (lf 3309923)) (node (node (lf 14429905047) (lf 860277698176778252) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 91270471270436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 2040039) (lf 13087752250)) (node (node (lf 10805813393) (lf 1098983323848310826) (lf 10805813393) (lf 10805813393)) (node (lf 113812943986823) (lf 990883183661285414) (lf 113812943986823) (lf 113812943986823)) (lf 9150697582724241866934) (lf 9298059812248247402512))) (node (node (node (lf 40134926082057) (lf 819749693805723692) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 90169080578056) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 990893079265935416) (lf 121510330785989) (lf 121510330785989)) (lf 3309861)) (node (node (lf 44533509398541) (lf 116560447045686) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538930286629) (lf 107761535320076) (lf 33538930286629) (lf 33538930286629)) (lf 1135028616763703452) (lf 3416479)) (node (node (lf 14698111123) (lf 860277698713649172) (lf 14698111123) (lf 14698111123)) (node (lf 33539064438813) (lf 6936777502612443775012) (lf 33539064438813) (lf 33539064438813)) (lf 2072811) (lf 16912769148)) (node (node (lf 88255274378863047984037892) (lf 1004410480989077554) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514207752328) (lf 9002857878166480322602) (lf 110514207752328) (lf 110514207752328)) (lf 16980598971) (lf 11677319192)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 14966816828) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1495245659191197764) (lf 990895278289027120) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 16980353213)) (node (node (lf 10403029131) (lf 9150485875051465343020) (lf 10403029131) (lf 10403029131)) (node (lf 11611185293) (lf 103363220307976) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553951382) (lf 945866977925791818) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195205)) (node (node (lf 14161207443) (lf 8265069196502723313736) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 882786895388868628) (lf 135801968320663) (lf 135801968320663)) (lf 843877) (lf 13087506460)) (node (node (lf 8117288054694580748428) (lf 860285396368900132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 11006509092) (lf 516151) (lf 516151)) (lf 9224480056519836713138) (lf 8043537100045640073232))) (node (node (node (lf 4630814725) (lf 819747494782468136) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 14966931530) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412361) (lf 16375513136) (lf 53331750412361) (lf 53331750412361)) (lf 3162371)) (node (node (lf 86321394720907) (lf 109962840309806) (lf 86321394720907) (lf 86321394720907)) (node (lf 11215841098488869093392) (lf 738667310071709708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9224371956382669815962) (lf 3359067)) (node (node (lf 116558702747794) (lf 1004400582565707784) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279021593) (lf 9002857866071852417044) (lf 66524279021593) (lf 66524279021593)) (lf 1089999768120737954) (lf 102265520603188)) (node (node (lf 1564823) (lf 1004400584578973734) (lf 1564823) (lf 1564823)) (node (lf 97926681115941660810297348) (lf 7231952430489609371686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8121147479) (lf 109960827043856))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 6789032397843495747592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 9002857885863061717048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3391773)) (node (node (lf 9731956875) (lf 13422362676) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 76971183046668) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 139103322218715) (lf 3277173)) (node (node (lf 10330428900450345598984) (lf 1004400582834143244) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 7231889378995314442276) (lf 138001394393259) (lf 138001394393259)) (lf 2039977) (lf 13423370312)) (node (node (lf 303139) (lf 107764957872176) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 882798990016774186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1693423836756623416) (lf 8265123208911926280208))) (node (node (node (lf 92918464454791) (lf 1008900880973856812) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124898341) (lf 765686706665242632) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704470319253) (lf 134152767569976) (lf 134704470319253) (lf 134704470319253)) (lf 3227943)) (node (node (lf 79724190736521) (lf 123157785346106) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 8117477196528920117260) (lf 64325255864357) (lf 64325255864357)) (lf 778327) (lf 3383707)) (node (node (lf 33537050976269) (lf 860285395295158292) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 9002812838871671652388) (lf 68723570810925) (lf 68723570810925)) (lf 7449960527) (lf 79168327057424)) (node (node (lf 774711505958748292) (lf 14966734898) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129207314800843) (lf 120957688315946) (lf 129207314800843) (lf 129207314800843)) (lf 16846250171) (lf 117653515960344)))) (node (node (node (node (lf 1597579) (lf 8265042150715703230492) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 909834889686761540) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 13153894448) (lf 44535523139655) (lf 44535523139655)) (lf 974959)) (node (node (lf 13624270987) (lf 9150593961442522431532) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 9127460872) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398278219) (lf 14093533264) (lf 51133398278219) (lf 51133398278219)) (lf 3457353)) (node (node (lf 1220629) (lf 9298113886230101524552) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7305712375291212873748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 876647) (lf 1008898686447255592)) (node (node (lf 8117414157133615890572) (lf 860290893927120932) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564847) (lf 765703199339659302) (lf 1564847) (lf 1564847)) (lf 68727329169461) (lf 6420241635954756255760))) (node (node (node (lf 13221568645) (lf 927833887449972776) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 1826896) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416017) (lf 846774591849726002) (lf 5436416017) (lf 5436416017)) (lf 3293449)) (node (node (lf 95117487743109) (lf 119858445107246) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 765688905688498188) (lf 1466419) (lf 1466419)) (lf 53332555816989) (lf 3318163)) (node (node (lf 1237015) (lf 1004410478170505224) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 1098959680724140052) (lf 16644513974) (lf 16644513974)) (lf 7449927751) (lf 113260637044788)) (node (node (lf 8191210140627507527822) (lf 1099000915765919782) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 109964384813188) (lf 7305757421183091310630) (lf 109964384813188) (lf 109964384813188)) (lf 16712130791) (lf 119856431841296))) (node (node (node (lf 13355835527) (lf 8043681228427855724584) (lf 13355835527) (lf 13355835527)) (node (lf 129204361732267) (lf 8117197971152999383048) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995625029) (lf 107764488110136) (lf 51132995625029) (lf 51132995625029)) (lf 3522845)) (node (node (lf 11745222795) (lf 16643981364) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 6936804511016068513804) (lf 31339638579221) (lf 31339638579221)) (lf 139103053766813) (lf 3424633)) (node (node (lf 6107144219) (lf 882810539720867852) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 93469494558756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1925227) (lf 14362632278)) (node (node (lf 1351843) (lf 1564720) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 6789203553321033809962) (lf 40136939708425) (lf 40136939708425)) (lf 136905708437688) (lf 92362466721816))) (node (node (node (lf 756683911430455428) (lf 8264961094718503436332) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055082509) (lf 846751500763267080) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470204565) (lf 909830484191166524) (lf 134704470204565) (lf 134704470204565)) (lf 3359023)) (node (node (lf 79724123619464) (lf 113263120072776) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325524299797) (lf 738671705970737172) (lf 64325524299797) (lf 64325524299797)) (lf 1827031) (lf 756683906732064784)) (node (node (lf 85837127663781805736280076) (lf 1004406080929234964) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900734476825231388) (lf 9002839860469435924516) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 7852679251) (lf 1116971880478343184)) (node (node (lf 30239724216359) (lf 1004406083345154104) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 846777889042399280) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 68727329235005) (lf 14227767320))))) (node (node (node (node (node (lf 1106053) (lf 783712100559470620) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 14966784056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241738821) (lf 990893079265738800) (lf 6241738821) (lf 6241738821)) (lf 139105067245789)) (node (node (lf 900812294115631236) (lf 117659287601196) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 95119232770189) (lf 1098953083654111240) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653250196) (lf 108864805060676) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3359031)) (node (node (lf 3422724115) (lf 123159127523406) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 738671708118220820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12987084341976450695200) (lf 1335320)) (node (node (lf 103914654638229) (lf 945860935041040404) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150198956) (lf 9002857874867945439268) (lf 138551150198956) (lf 138551150198956)) (lf 16443662547) (lf 6346436645261274316816))) (node (node (node (lf 1409359877) (lf 94569274638376) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 14966882372) (lf 26940786663433) (lf 26940786663433)) (node (lf 122059683872966) (lf 13556596784) (lf 122059683872966) (lf 122059683872966)) (lf 2023647)) (node (node (lf 1140957195) (lf 1008901980485484590) (lf 1140957195) (lf 1140957195)) (node (lf 104465350082726) (lf 81373255860236) (lf 104465350082726) (lf 104465350082726)) (node (lf 138003542139091) (lf 134155183489116) (lf 138003542139091) (lf 138003542139091)) (lf 3408207)) (node (node (lf 83417800140907063963435012) (lf 12818571312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 7231952420594004721684) (lf 66524279136309) (lf 66524279136309)) (lf 1892547) (lf 837764099630121004)) (node (node (lf 1564833) (lf 1004413778584485924) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 91264834207782) (lf 680003) (lf 680003)) (lf 136905641320661) (lf 95667175669776))) (node (node (node (lf 13221666949) (lf 102265856147496) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 14765514844) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 11946033202) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3195157)) (node (node (lf 774698310208405636) (lf 837769590141796404) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031319405306755432466) (lf 765688907835981836) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 8389402717) (lf 3514795)) (node (node (lf 14429642899) (lf 14966390792) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 6789149506826970382372) (lf 33539064487979) (lf 33539064487979)) (lf 16577781959) (lf 12215148598)) (node (node (lf 2214797329) (lf 12819185706) (lf 2214797329) (lf 2214797329)) (node (lf 43435608825863) (lf 909818389563260966) (lf 43435608825863) (lf 43435608825863)) (lf 16577781975) (lf 7822320286348798918672))) (node (node (node (lf 22541666230281) (lf 95669054717996) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 9002677715489687502856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045637) (lf 111063023042616) (lf 64327672045637) (lf 64327672045637)) (lf 3195173)) (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 8117396131735627300876) (lf 29140480991253) (lf 29140480991253)) (lf 1008927827197329564) (lf 3219847)) (node (node (lf 12550643867) (lf 14966423564) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504365) (lf 90165322580004) (lf 33539064504365) (lf 33539064504365)) (lf 16846250187) (lf 15033983072)) (node (node (lf 29140078370853) (lf 860290894866645042) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 9002839863767970807850) (lf 110514274869385) (lf 110514274869385)) (lf 16980599027) (lf 94561490010136)))) (node (node (node (node (lf 1597573) (lf 954848888547082268) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 1004410481660166204) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436383245) (lf 909830483788398640) (lf 5436383245) (lf 5436383245)) (lf 16980549853)) (node (node (lf 5033287691) (lf 138550008840236) (lf 5033287691) (lf 5033287691)) (node (lf 11611234445) (lf 828737103596027912) (lf 11611234445) (lf 11611234445)) (node (lf 118211661586583) (lf 120959433146436) (lf 118211661586583) (lf 118211661586583)) (lf 3326269)) (node (node (lf 10403094675) (lf 136353804124246) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 93468420816916) (lf 135802102669479) (lf 135802102669479)) (lf 123709958095008) (lf 89620667072540)) (node (node (lf 121508719730837) (lf 1099000914557960212) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150084252) (lf 108862657576996) (lf 138551150084252) (lf 138551150084252)) (lf 16846315731) (lf 7379454313390888255504))) (node (node (node (lf 4630618117) (lf 7379481348182792060968) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 14966898758) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465225) (lf 134148203872304) (lf 5436465225) (lf 5436465225)) (lf 8658067577)) (node (node (lf 3020038157) (lf 7822239238048180518958) (lf 3020038157) (lf 3020038157)) (node (lf 26941189365777) (lf 7231862344203410636812) (lf 26941189365777) (lf 26941189365777)) (lf 8191345281055680184474) (lf 3359063)) (node (node (lf 117108525670547) (lf 1004384089891045384) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638497305) (lf 9002839851673342902292) (lf 31339638497305) (lf 31339638497305)) (lf 1925283) (lf 1008900885470511148)) (node (node (lf 1564827) (lf 990896932388569124) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 6789203551122010554406) (lf 1728707) (lf 1728707)) (lf 138554908754132) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 116559507521576) (lf 4764803079) (lf 4764803079)) (node (lf 32438747488267) (lf 6051162634893771505672) (lf 32438747488267) (lf 32438747488267)) (node (lf 133604958691475) (lf 7305757431078695960632) (lf 133604958691475) (lf 133604958691475)) (lf 3424537)) (node (node (lf 3154255887) (lf 12482723892) (lf 3154255887) (lf 3154255887)) (node (lf 837769598262853778) (lf 846753699786522636) (lf 837769598262853778) (lf 837769598262853778)) (lf 68725718556701) (lf 3342691)) (node (node (lf 963870385950048390) (lf 860280996711710732) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 765702099828031524) (lf 103916399648939) (lf 103916399648939)) (lf 1892553) (lf 927843788759089210)) (node (node (lf 15100813469) (lf 105015306240048) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 120957419880486) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2039929) (lf 7896134284241535614992))) (node (node (node (lf 79790579942186610048679940) (lf 837764092583641132) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 9002749773083725561864) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206611) (lf 1098979471933440056) (lf 134705007206611) (lf 134705007206611)) (lf 3326245)) (node (node (lf 44533509398537) (lf 136351656640566) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538930286613) (lf 108861046964236) (lf 33538930286613) (lf 33538930286613)) (lf 1135030266232471708) (lf 3506557)) (node (node (lf 12550627467) (lf 1004393986301149204) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 7305712384087305895972) (lf 68723570860077) (lf 68723570860077)) (lf 1925293) (lf 16913031292)) (node (node (lf 88255274414891845003001860) (lf 891817741525762098) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 107763548586026) (lf 1663051) (lf 1663051)) (lf 16846315739) (lf 426008)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1098983325056270396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249052440094292082700) (lf 1098981670956531760) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 1139548161054572732)) (node (node (lf 11476770955) (lf 9298059827641410191404) (lf 11476770955) (lf 11476770955)) (node (lf 12684992653) (lf 107761266884616) (lf 12684992653) (lf 12684992653)) (node (lf 1108007568553853078) (lf 13556645962) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293509)) (node (node (lf 14161240211) (lf 8043735289215570313288) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 909808493555744788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 876645) (lf 837761900606865448)) (node (node (lf 8117414157133615939732) (lf 1004400584444756004) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516143) (lf 1098968476817162276) (lf 516143) (lf 516143)) (lf 2007157) (lf 8264898028930557345808))) (node (node (node (lf 9463472261) (lf 837761893560385576) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 1099000918181838922) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523123217) (lf 6936804531906789441586) (lf 44535523123217) (lf 44535523123217)) (lf 3187075)) (node (node (lf 95117487743115) (lf 113261375242286) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369121227842879528) (lf 90169349013516) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1810525) (lf 3391835)) (node (node (lf 116558232961156) (lf 860288693024784392) (lf 116558232961156) (lf 116558232961156)) (node (lf 136901614297257) (lf 107762072190996) (lf 136901614297257) (lf 136901614297257)) (lf 7852564549) (lf 1335348)) (node (node (lf 1826967) (lf 1004406082137194534) (lf 1826967) (lf 1826967)) (node (lf 117111478853765) (lf 828753596270444582) (lf 117111478853765) (lf 117111478853765)) (lf 8121147447) (lf 113259361976336))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 6936606350433440595976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206032956583854226) (lf 7453367412465659838520) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3440925)) (node (node (lf 9731956871) (lf 13825065012) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 9395634188) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 123709890977949) (lf 3309941)) (node (node (lf 1269787) (lf 860288693293219852) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 7305676355290286866468) (lf 102816351084699) (lf 102816351084699)) (lf 1646761) (lf 13825761358)) (node (node (lf 319523) (lf 108864469516336) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 909820588183650346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712130805) (lf 9298140877041540218896))) (node (node (node (lf 110510650499207) (lf 100067101294636) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 93467615510536) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206597) (lf 107764756545596) (lf 134705007206597) (lf 134705007206597)) (lf 3162411)) (node (node (lf 88520417976457) (lf 138550948364346) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 9395896332) (lf 64325255864341) (lf 64325255864341)) (lf 778319) (lf 1597475)) (node (node (lf 51131384569877) (lf 1004400583371014164) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 6936804524210208047140) (lf 68723570810909) (lf 68723570810909)) (lf 7449731119) (lf 9663873040)) (node (node (lf 92370051022980) (lf 1098983324385181746) (lf 92370051022980) (lf 92370051022980)) (node (lf 1053962173398212802) (lf 828760191729549360) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846119099) (lf 119852807651352)))) (node (node (node (node (lf 1335443) (lf 9298059818845317169180) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 107764957970500) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556295) (lf 990899676335603760) (lf 61028197556295) (lf 61028197556295)) (lf 115457138689183988937637950)) (node (node (lf 11476885643) (lf 837765192095268910) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 990866690986868744) (lf 26941189316623) (lf 26941189316623)) (node (lf 104576584825608357357961290) (lf 14764703824) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375437)) (node (node (lf 29139004497941) (lf 8265123239698251857992) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 801722102901522452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 942187) (lf 1116985077504344104)) (node (node (lf 86441664369572614215221262) (lf 1004406082002976804) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 801731996492890150) (lf 1597507) (lf 1597507)) (lf 112434528969722038816768052) (lf 94567664025616))) (node (node (node (lf 10000375941) (lf 981877083783725096) (lf 10000375941) (lf 10000375941)) (node (lf 12416524453) (lf 14094426194) (lf 12416524453) (lf 12416524453)) (node (lf 6510223377) (lf 103366038880306) (lf 6510223377) (lf 6510223377)) (lf 3244301)) (node (node (lf 95118293082253) (lf 123156980039726) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439284441139) (lf 6789167508031340363788) (lf 32439284441139) (lf 32439284441139)) (lf 8389369947) (lf 3375457)) (node (node (lf 3691192343) (lf 891817738707189768) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 115458653700116) (lf 136351858475176) (lf 136351858475176)) (lf 6912794663) (lf 116559171977268)) (node (node (lf 1318945) (lf 105014769352746) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 846767994779959334) (lf 954873085387358340) (lf 954873085387358340)) (lf 16712130775) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 8265042157312772997160) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 9002641686692668473352) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 8117450199120411656248) (lf 64327672045651) (lf 64327672045651)) (lf 3359007)) (node (node (lf 13892706443) (lf 16912449588) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 7231952416195958210572) (lf 64325255864371) (lf 64325255864371)) (lf 139103322218709) (lf 3449251)) (node (node (lf 6107127827) (lf 891817738975625228) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029082) (lf 828752495148138532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7181262891) (lf 14362894422)) (node (node (lf 1368227) (lf 1826864) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 6936777505910978658346) (lf 44535120453641) (lf 44535120453641)) (lf 2056315) (lf 11274616856))) (node (node (node (lf 900799099506311300) (lf 7379535393577343860780) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538393350157) (lf 909801896485978120) (lf 33538393350157) (lf 33538393350157)) (node (lf 1098999269653364932) (lf 9002920938456868274236) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3408175)) (node (node (lf 87970662170764) (lf 116561655005256) (lf 87970662170764) (lf 87970662170764)) (node (lf 64324987297813) (lf 6567779561946705330196) (lf 64324987297813) (lf 64324987297813)) (lf 1827023) (lf 10939924496)) (node (node (lf 86322065875085) (lf 882810540257738772) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399599773) (lf 7231970443788607258660) (lf 103916399599773) (lf 103916399599773)) (lf 7852679219) (lf 6198808649475800924176)) (node (node (lf 30239321546759) (lf 882810542673657912) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058124478159274122) (lf 882806686598234160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 14020102025499227619420) (lf 16643981336))))) (node (node (node (node (node (lf 1138821) (lf 6862972507520915324956) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 1098983324787834936) (lf 100617059377319) (lf 100617059377319)) (node (lf 5033730061) (lf 1098979471933243440) (lf 5033730061) (lf 5033730061)) (lf 139105067245757)) (node (node (lf 1138699) (lf 119858310889516) (lf 1138699) (lf 1138699)) (node (lf 11611234469) (lf 97865662087176) (lf 11611234469) (lf 11611234469)) (node (lf 12618104422856248672278) (lf 111063828348996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359035)) (node (node (lf 5570207763) (lf 136353267253326) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 90169885884436) (lf 101717107957927) (lf 101717107957927)) (lf 106390194929471084095471648) (lf 1597464)) (node (node (lf 103914654638221) (lf 12819005460) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150198940) (lf 7453367401470543560740) (lf 138551150198940) (lf 138551150198940)) (lf 16443662515) (lf 6420223621556246741008))) (node (node (node (lf 2483101701) (lf 7379472340983537303592) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 1098986074036666436) (lf 31338833174537) (lf 31338833174537)) (node (lf 999912930287337614) (lf 990902974870536240) (lf 999912930287337614) (lf 999912930287337614)) (lf 2023615)) (node (node (lf 1946263563) (lf 1135002771930906670) (lf 1946263563) (lf 1946263563)) (node (lf 104465350082702) (lf 738667307924226060) (lf 104465350082702) (lf 104465350082702)) (lf 138003542139083) (lf 3440975)) (node (node (lf 83418980840614172431630340) (lf 1564767) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 828743700665794580) (lf 31339772715033) (lf 31339772715033)) (lf 1892515) (lf 11544059948)) (node (node (lf 1826977) (lf 945860936114782244) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 11140464678) (lf 1614019) (lf 1614019)) (lf 139104933028053) (lf 819734300642934800))) (node (node (node (lf 13221798021) (lf 7379535391378320605224) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 14967079004) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092925651) (lf 1098976173398556722) (lf 133605092925651) (lf 133605092925651)) (lf 3277077)) (node (node (lf 774704907479523466) (lf 12214255668) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816619585683) (lf 93467883945996) (lf 102816619585683) (lf 102816619585683)) (lf 6510321693) (lf 3539297)) (node (node (lf 12282159239) (lf 860268902083624972) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 6936723459416915230756) (lf 32439015923739) (lf 32439015923739)) (lf 16577781927) (lf 13087719478)) (node (node (lf 6509830169) (lf 14966669354) (lf 6509830169) (lf 6509830169)) (node (lf 56630687883271) (lf 8117477210822571278374) (lf 56630687883271) (lf 56630687883271)) (lf 16577781943) (lf 8265042144118633463824))) (node (node (node (lf 40133852274697) (lf 7379481350381815316524) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913990596238000266) (lf 738665108900970504) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995510293) (lf 8117477220718175928376) (lf 51132995510293) (lf 51132995510293)) (lf 3227941)) (node (node (lf 26939175837705) (lf 7822257256844736544822) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 846753701128798220) (lf 64324987412517) (lf 64324987412517)) (lf 9298167940976811344028) (lf 3375485)) (node (node (lf 14698127515) (lf 1098983321835044876) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 11006246948) (lf 33539064504349) (lf 33539064504349)) (lf 16846250155) (lf 16644333688)) (node (node (lf 88253503491431971867082756) (lf 1004406082942500914) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512009) (lf 846770193803214890) (lf 13490512009) (lf 13490512009)) (lf 16980599019) (lf 11543085080)))) (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1004413780195098684) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787917) (lf 103359462211632) (lf 6241787917) (lf 6241787917)) (lf 16980549821)) (node (node (lf 5033517067) (lf 7600959372857044434988) (lf 5033517067) (lf 5033517067)) (node (lf 103915460010125) (lf 101164197019656) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951430) (lf 134153572876356) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3350935)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 801722100888240148) (lf 100617327796375) (lf 100617327796375)) (lf 123709958095008) (lf 837759151358033948)) (node (node (lf 121508719730829) (lf 860280998322323492) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564735) (lf 9002902910864219226148) (lf 1564735) (lf 1564735)) (lf 16846315699) (lf 7600815242275805528080))) (node (node (node (lf 2483200005) (lf 7822203205952626606120) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 1098987173548294214) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223439) (lf 1098993765584617520) (lf 6510223439) (lf 6510223439)) (lf 8658067553)) (node (node (lf 3020136461) (lf 102266258800686) (lf 3020136461) (lf 3020136461)) (node (lf 26941189333009) (lf 7305649320498383061004) (lf 26941189333009) (lf 26941189333009)) (lf 9224371956933029675162) (lf 3408215)) (node (node (lf 117108525670533) (lf 860277697908342792) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279119913) (lf 846758099175309332) (lf 66524279119913) (lf 66524279119913)) (lf 1990851) (lf 11678277678)) (node (node (lf 1826971) (lf 1098983323445657636) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 6936777503711955402790) (lf 1613893) (lf 1613893)) (lf 138555110105300) (lf 9150404794865009737744))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 6272523563778688778248) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 846777890384609336) (lf 133605361377491) (lf 133605361377491)) (lf 3490073)) (node (node (lf 5301739535) (lf 900822184887795764) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 882782497342357516) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 8389369885) (lf 3285391)) (node (node (lf 31337759285257) (lf 105012756086796) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 6789167521225479897124) (lf 138001394393267) (lf 138001394393267)) (lf 1892521) (lf 1008908582051905594)) (node (node (lf 15100813457) (lf 105015708942384) (lf 15100813457) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 828755793683021866) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1693423836756623476) (lf 8265069165716397735952))) (node (node (node (lf 79791760605864921497911300) (lf 11543150636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350187) (lf 6936723444023752441864) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510330785941) (lf 115461069619256) (lf 121510330785941) (lf 121510330785941)) (lf 3162407)) (node (node (lf 82209907356971112272592904) (lf 138550679928886) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325524332597) (lf 909804095912099852) (lf 64325524332597) (lf 64325524332597)) (lf 794719) (lf 3539325)) (node (node (lf 14698373275) (lf 860280997248581652) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 801730898994544676) (lf 68723570860061) (lf 68723570860061)) (lf 2072749) (lf 702640708586242064)) (node (node (lf 88255274414894044026257412) (lf 1004413779524010034) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6107553867) (lf 111062083518506) (lf 6107553867) (lf 6107553867)) (lf 16846315707) (lf 113254932578328)))) (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1099000917242314812) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1495245659191197708) (lf 909834881834975280) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 1056879)) (node (node (lf 13624254603) (lf 8265069181109560524844) (lf 13624254603) (lf 13624254603)) (node (lf 846771849111306380) (lf 891787498379329544) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9076798001593970114710) (lf 990902974870585418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342661)) (node (node (lf 14161436819) (lf 8265096218100487585864) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 9932505108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 942181) (lf 11275624488)) (node (node (lf 8117414157133615939724) (lf 860288694903832612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564859) (lf 120957285662756) (lf 1564859) (lf 1564859)) (lf 68727597867093) (lf 9150341744470226436112))) (node (node (node (lf 10000343173) (lf 11274715176) (lf 10000343173) (lf 10000343173)) (node (lf 12416524455) (lf 115461539381328) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412305) (lf 828760193340211250) (lf 53331750412305) (lf 53331750412305)) (lf 3293443)) (node (node (lf 95118293049483) (lf 116559910174766) (lf 95118293049483) (lf 95118293049483)) (node (lf 11215841098488869093392) (lf 6789149493632830849036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510321755) (lf 3473755)) (node (node (lf 954848892909928580) (lf 1004406080123928584) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630952) (lf 9002902902068126203924) (lf 12416630952) (lf 12416630952)) (lf 7852564517) (lf 1597492)) (node (node (lf 1564815) (lf 12819152934) (lf 1564815) (lf 1564815)) (node (lf 116561655931074) (lf 101166210285606) (lf 116561655931074) (lf 116561655931074)) (lf 7986667575) (lf 116557896908816))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 7231754255613330292744) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 882806687403638840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3473693)) (node (node (lf 11745239183) (lf 14227767348) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286643) (lf 990868890009862156) (lf 33538930286643) (lf 33538930286643)) (lf 139103053766869) (lf 3252619)) (node (node (lf 1946378251) (lf 860290892316508172) (lf 1946378251) (lf 1946378251)) (node (lf 138001260109995) (lf 7453250307880231714852) (lf 138001260109995) (lf 138001260109995)) (lf 16711753897) (lf 13826023502)) (node (node (lf 352291) (lf 12818448432) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 93463857463338) (lf 1646665) (lf 1646665)) (lf 16712130745) (lf 9298167898639304491024))) (node (node (node (lf 92918464454789) (lf 7379517379178834346028) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898317) (lf 801715503818473480) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510330671253) (lf 108864268189756) (lf 121510330671253) (lf 121510330671253)) (lf 3195179)) (node (node (lf 720655664502898824) (lf 9298059835337991585850) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661720085) (lf 990868890010124300) (lf 33538661720085) (lf 33538661720085)) (lf 1843423) (lf 89619861536784)) (node (node (lf 85837127537679366701088780) (lf 860288693830090772) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570745373) (lf 828752496758816804) (lf 68723570745373) (lf 68723570745373)) (lf 1990771) (lf 900799095143333904)) (node (node (lf 94569074278532) (lf 1099000916571226162) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 846774590507466800) (lf 981897982089117834) (lf 981897982089117834)) (lf 9298289549712696230074) (lf 12214255640)))) (node (node (node (node (lf 1597587) (lf 9298113862040845713436) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 945863686705791044) (lf 31338833174565) (lf 31338833174565)) (node (lf 100948774286038799349235726) (lf 1098986069003108400) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2056439)) (node (node (lf 13624369291) (lf 11677368366) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 120955406614536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357961242) (lf 16375513168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391821)) (node (node (lf 46731190542357) (lf 9298167929425630068808) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 97866467393556) (lf 1515577) (lf 1515577)) (lf 106994141370981130044981282) (lf 1134999476013858856)) (node (node (lf 1319067) (lf 882810541331480612) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 828753594659766310) (lf 565315) (lf 565315)) (lf 112434676543674628493180980) (lf 7379472327789397770256))) (node (node (node (lf 11074117765) (lf 1008898681950601256) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 14966997074) (lf 11342749833) (lf 11342749833)) (node (lf 53331750363153) (lf 9002857882564526833714) (lf 53331750363153) (lf 53331750363153)) (lf 3375377)) (node (node (lf 95118293049477) (lf 136351119769646) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439284424723) (lf 6936741460621285212172) (lf 32439284424723) (lf 32439284424723)) (lf 68725718605853) (lf 3408225)) (node (node (lf 5838675991) (lf 105012487913480) (lf 5838675991) (lf 5838675991)) (node (lf 136351858475176) (lf 120956211920916) (lf 136351858475176) (lf 136351858475176)) (lf 2023655) (lf 116553870237748)) (node (node (lf 2214830105) (lf 860285396771553322) (lf 2214830105) (lf 2214830105)) (node (lf 116561454579844) (lf 9002857875967457067046) (lf 116561454579844) (lf 116561454579844)) (lf 16712130743) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 8265069178910537269288) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 6051198663690790535176) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 9002893914660080746552) (lf 64327135158341) (lf 64327135158341)) (lf 3408159)) (node (node (lf 11745222791) (lf 1008916274136809524) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834789) (lf 7453313345080875483148) (lf 33538661834789) (lf 33538661834789)) (lf 123709890928797) (lf 3473785)) (node (node (lf 6107389979) (lf 1004413776973873164) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 846766893926055972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2056427) (lf 14631067738)) (node (node (lf 1400995) (lf 134153237332016) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 6936804527508742930474) (lf 44535120437257) (lf 44535120437257)) (lf 8389615707) (lf 954855485616750616))) (node (node (node (lf 7379454313395251101828) (lf 7822257251347178405932) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124849165) (lf 74772159791112) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098999269653364884) (lf 12617121852) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211569)) (node (node (lf 87970662170760) (lf 123158724870216) (lf 87970662170760) (lf 87970662170760)) (node (lf 1499191) (lf 6789140490831622602772) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 13087408144)) (node (node (lf 103914386186389) (lf 1004410478975811604) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 7453331372673524531236) (lf 139100906021021) (lf 139100906021021)) (lf 7718199347) (lf 702640710196887568)) (node (node (lf 56628540153895) (lf 105015709139000) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436432453) (lf 909828284765110320) (lf 5436432453) (lf 5436432453)) (lf 114852675792889672658288700) (lf 92369446043676))))) (node (node (node (node (node (lf 1204357) (lf 837755296490618908) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 1099000916973879352) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241738765) (lf 882808885621522480) (lf 6241738765) (lf 6241738765)) (lf 16980599005)) (node (node (lf 2885787659) (lf 123156845821996) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 9002812823478508863496) (lf 103915460059277) (lf 103915460059277)) (node (lf 12618104422856248573974) (lf 13153992772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3506491)) (node (node (lf 5570453523) (lf 138552290541646) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 9002749779680795328532) (lf 135802102669491) (lf 135802102669491)) (lf 12987084341976450596896) (lf 756694358065217564)) (node (node (lf 103914386137229) (lf 14966489108) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135011022429847708) (lf 882795692287361060) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16577880275) (lf 756683905725431824))) (node (node (node (lf 4630585349) (lf 783718697629237288) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061861) (lf 1099000917779185732) (lf 31339370061861) (lf 31339370061861)) (node (lf 122059683872910) (lf 655408) (lf 122059683872910) (lf 122059683872910)) (lf 1827007)) (node (node (lf 1140957189) (lf 6863008546213539004462) (lf 1140957189) (lf 1140957189)) (node (lf 104465350049934) (lf 6789140486433576091660) (lf 104465350049934) (lf 104465350049934)) (lf 121510733373595) (lf 3457359)) (node (node (lf 83418980840616371454885892) (lf 860264503768612872) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 7748461254658811691028) (lf 66524279136297) (lf 66524279136297)) (lf 1990891) (lf 13087637548)) (node (node (lf 1269911) (lf 12819136548) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 990883183661023270) (lf 1630403) (lf 1630403)) (lf 138555110105330) (lf 9664102416))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (node (lf 32438613270539) (lf 16376127604) (lf 32438613270539) (lf 32438613270539)) (node (lf 118211795902611) (lf 134152364916786) (lf 118211795902611) (lf 118211795902611)) (lf 3293461)) (node (node (lf 774704907278172292) (lf 954863182198259764) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133602945163411) (lf 801717702841729036) (lf 133602945163411) (lf 133602945163411)) (lf 68725987057693) (lf 3162467)) (node (node (lf 14429642887) (lf 1004384090159480844) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 747687703466000420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15503777959) (lf 12483584058)) (node (node (lf 6509830161) (lf 990896932791222314) (lf 6509830161) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 11140726822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577650871) (lf 9150485859658302554128))) (node (node (node (lf 40134926016521) (lf 7822203208151649861676) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913991695749628042) (lf 6567779555349635563528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 12348686392) (lf 64327135043605) (lf 64327135043605)) (lf 3260709)) (node (node (lf 44531361882121) (lf 109963377180726) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 103363488743436) (lf 64324987412501) (lf 64324987412501)) (lf 1135030266232520860) (lf 3391869)) (node (node (lf 12550627475) (lf 1099000914021089292) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 6789203550022498926628) (lf 68723570860085) (lf 68723570860085)) (lf 15772246187) (lf 16644595832)) (node (node (lf 88255274414894044227608610) (lf 882810542271004722) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490495625) (lf 103365502009386) (lf 13490495625) (lf 13490495625)) (lf 16980599003) (lf 900814488306286616)))) (node (node (node (node (lf 1204359) (lf 7379535384781250838556) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 12819333180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241689613) (lf 12616958000) (lf 6241689613) (lf 6241689613)) (lf 139104664395965)) (node (node (lf 9597722763) (lf 8265042159511796252716) (lf 9597722763) (lf 9597722763)) (node (lf 12684992677) (lf 846751502105542664) (lf 12684992677) (lf 12684992677)) (node (lf 999917328870719638) (lf 13288210502) (lf 999917328870719638) (lf 999917328870719638)) (lf 3547567)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 846758097833033748) (lf 135801968418983) (lf 135801968418983)) (lf 15101313184) (lf 10940022812)) (node (node (lf 6936696433977169445004) (lf 105014366699556) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 909817290051633188) (lf 516155) (lf 516155)) (lf 16309182643) (lf 7895963147455695224848))) (node (node (node (lf 4630683653) (lf 8264925063722461151272) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335525) (lf 13557555274) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436465169) (lf 14764703792) (lf 5436465169) (lf 5436465169)) (lf 8658034785)) (node (node (lf 80999653353768227677749252) (lf 7822257252446690033710) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055115281) (lf 7453223273088327909388) (lf 26941055115281) (lf 26941055115281)) (lf 9224371956933029609626) (lf 3424599)) (node (node (lf 85771907383428) (lf 860285394489851912) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119897) (lf 103364025614356) (lf 66524279119897) (lf 66524279119897)) (lf 1990819) (lf 13087653934)) (node (node (lf 1237135) (lf 1099000915631702052) (lf 1237135) (lf 1237135)) (node (lf 5704851525) (lf 6936804525309719674918) (lf 5704851525) (lf 5704851525)) (lf 2023543) (lf 102264245534736))) (node (node (node (lf 9597689991) (lf 119858042454056) (lf 9597689991) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 6567671468958578475016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8929206034056162730178) (lf 103366441533496) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3375389)) (node (node (lf 5301985295) (lf 954865381221548084) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 909804095509233676) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 123709890978005) (lf 3482023)) (node (node (lf 10330428900450345598996) (lf 860285394758287372) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399583387) (lf 6936741473815424745508) (lf 103916399583387) (lf 103916399583387)) (lf 2040009) (lf 13423108168)) (node (node (lf 123156108116112) (lf 105015977410608) (lf 123156108116112) (lf 123156108116112)) (node (lf 8486430125394151096454) (lf 846770192460939306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13872528070710259515448) (lf 8265105194513416765456))) (node (node (node (lf 79791760605869319544422404) (lf 981879282806980652) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 91268592222216) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 9002956965054864048184) (lf 117112149942421) (lf 117112149942421)) (lf 3211559)) (node (node (lf 82209907429036952849072140) (lf 109963645616186) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339638464533) (lf 111060070252556) (lf 31339638464533) (lf 31339638464533)) (lf 778331) (lf 3359103)) (node (node (lf 1286173) (lf 105013292957716) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 97867541135396) (lf 33538661785629) (lf 33538661785629)) (lf 16913350828) (lf 774698303697911824)) (node (node (lf 94569275629730) (lf 12819251250) (lf 94569275629730) (lf 94569275629730)) (node (lf 50033081278475) (lf 11409162282) (lf 50033081278475) (lf 50033081278475)) (lf 16846250203) (lf 116553870114840)))) (node (node (node (node (lf 1335435) (lf 7822320292945868685340) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 891820491177246788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495245659191148556) (lf 107757508788272) (lf 1495245659191148556) (lf 1495245659191148556)) (lf 1007735)) (node (node (lf 11476787339) (lf 8043735273822407524396) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 108860778528776) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 120959835799626) (lf 1794139) (lf 1794139)) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 9150539933640156676168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1098959680723877908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 827427) (lf 13087604776)) (node (node (lf 8117414155484147122316) (lf 1004403882979688484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564855) (lf 134151425392676) (lf 1564855) (lf 1564855)) (lf 68727597867061) (lf 9297915697060171284496))) (node (node (node (lf 11074084997) (lf 900812289283096616) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 1564752) (lf 11342766217) (lf 11342766217)) (node (lf 6510223433) (lf 9002839868166017318962) (lf 6510223433) (lf 6510223433)) (lf 3211529)) (node (node (lf 86321394720901) (lf 117659421818926) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369121227708629008) (lf 747674509326467084) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 68725987057755) (lf 3490139)) (node (node (lf 116558702747780) (lf 882810539452432392) (lf 116558702747780) (lf 116558702747780)) (node (lf 136351858475176) (lf 9932767252) (lf 136351858475176) (lf 136351858475176)) (lf 6778560549) (lf 109962102112308)) (node (node (lf 1826959) (lf 14966636582) (lf 1826959) (lf 1826959)) (node (lf 954873085387358340) (lf 9002839861568947552294) (lf 954873085387358340) (lf 954873085387358340)) (lf 16712130803) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 7600959370658021179432) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 76974940848136) (lf 96218878664843) (lf 96218878664843)) (node (lf 1744981) (lf 7748515317645549535288) (lf 1744981) (lf 1744981)) (lf 3490077)) (node (node (lf 13892722831) (lf 14362001460) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579237) (lf 1098955282677366796) (lf 31339638579237) (lf 31339638579237)) (lf 121510733455517) (lf 3375481)) (node (node (lf 3959660571) (lf 1004406080392364044) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 765702101975515172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 136354878521512) (lf 14228676692)) (node (node (lf 417827) (lf 115461539381296) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 11408900138) (lf 44535120453701) (lf 44535120453701)) (lf 16712114361) (lf 774711497837576216))) (node (node (node (lf 110512261177481) (lf 7822239236948668891180) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538393350181) (lf 828737101985349640) (lf 33538393350181) (lf 33538393350181)) (node (lf 134705007206549) (lf 9002902924058358759484) (lf 134705007206549) (lf 134705007206549)) (lf 3391789)) (node (node (lf 720655664502898824) (lf 8043735281518988918842) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299813) (lf 120955675049996) (lf 64325524299813) (lf 64325524299813)) (lf 1827035) (lf 756694357259911184)) (node (node (lf 85837127663781805736280084) (lf 860290892853379092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95509714816837451367415836) (lf 101166076067876) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8255348851) (lf 954842291477086224)) (node (node (lf 1368103) (lf 860290895269298232) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 97861903990832) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2072701) (lf 13422362648)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298140883638609985564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1004418178778546244) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 13288128560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056415)) (node (node (lf 13624500363) (lf 954858784151732270) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 134149546344456) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 120960372670546) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457357)) (node (node (lf 46732801155093) (lf 8265105228598277226574) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813353) (lf 9002812830075578630164) (lf 31339772813353) (lf 31339772813353)) (lf 1925351) (lf 94568939159596)) (node (node (lf 1319063) (lf 891817740586237988) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 846767993437683750) (lf 581699) (lf 581699)) (lf 112434676557187076642734132) (lf 7600833256674315042832))) (node (node (node (lf 13221601413) (lf 100066832859176) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 1098993770618060882) (lf 12416524425) (lf 12416524425)) (node (lf 50033618231379) (lf 107764085456946) (lf 50033618231379) (lf 50033618231379)) (lf 3457297)) (node (node (lf 6346382602072256233604) (lf 138550143057966) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 63225878470707) (lf 7231889365801174908940) (lf 63225878470707) (lf 63225878470707)) (lf 6510321749) (lf 3440993)) (node (node (lf 5838921751) (lf 945860934235734024) (lf 5838921751) (lf 5838921751)) (node (lf 16644513960) (lf 134150351650836) (lf 16644513960) (lf 16644513960)) (lf 1892551) (lf 123156241842228)) (node (node (lf 2214830097) (lf 882810541734133802) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 882796791798988838) (lf 1630279) (lf 1630279)) (lf 16577880279) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 8265105207707556298792) (lf 13356032135) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 6567707497755597504520) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 891813886658396216) (lf 46734814781461) (lf 46734814781461)) (lf 3490079)) (node (node (lf 13892706439) (lf 1008919572671742004) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834773) (lf 828739302619283468) (lf 33538661834773) (lf 33538661834773)) (lf 139103322218653) (lf 3506553)) (node (node (lf 10537361555) (lf 945860934504169484) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 882795691481890852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1925323) (lf 14631329882)) (node (node (lf 1466531) (lf 860288695843356722) (lf 1466531) (lf 1466531)) (node (lf 1477224663142154308) (lf 828755795293700138) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 8389615675) (lf 1008898681950502936))) (node (node (node (lf 900812293645844612) (lf 109962706092076) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11068316686594672508964) (lf 9127198728) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1098995421161226388) (lf 1098981670956695612) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244337)) (node (node (lf 87970662154376) (lf 136352864600136) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772796967) (lf 6936714443421567451156) (lf 31339772796967) (lf 31339772796967)) (lf 12987084341976450695248) (lf 92369915805720)) (node (node (lf 103914386186381) (lf 891817739512496148) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 846766895268331556) (lf 139100905906333) (lf 139100905906333)) (lf 16577896691) (lf 85771570872336)) (node (node (lf 30239724199943) (lf 945860937456959544) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241787979) (lf 101160438923312) (lf 6241787979) (lf 6241787979)) (lf 14020102025499227422780) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p19976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8428e46318dc218c2354c6e10d51186e377861a8a3b1b1c28e465f8d96147232dc6c90a39066e32f819a8c6b196c0cd40018c6a0002318c631000119460e084ed0a0a1af4374865102ae05dc37385df0bfa1aec378868505ce0d1a6a3c04308ea0ef21a3c38f068d0d261c78348890b13c4242448789e2121a20ec4f308391086279842088870e8c2214d4589da140a27fc4ed09fd140627685009a6b0e5469a43bb874a0eea690c1db1a41329e1d28ca69a4b0e946924d2b83ba34aa68ec3951a3907d60ec81f49a13156c6844cf1875233c222ac58f08a9338e1d48ce28a17072c2854ce9875233a266fc3a519bd19361d2864c995f136465742a387320a8a0f7c1d903dd097e0ee825e84c70774131426183ba09821dcc3a5077112a627b84a8876f0e941db43bd874a0ef21dac3a507690fee1d483fa87eb0ea41fa43f387520fca63fc1df18fd109627d8424884713ec211442989f610a218ac39706290c661cb831886370e5c18d435f872a0d7a1acc39506b10d5e1ca8356842b076c10a421783b6085a132c1dd04c90b2e0ef82ca859f077c167445187561142107c1db041d0f461d383d0892b13e424a449389f2124a248c4f909210c4e1cb8312862f0e5c18b42d383be0b4a166c1df05990b460ef82d084cf077413343d3874e0f4a1e7c3a7079d0f2e1d383ca879b0e9c1e643f787520fda1fcc3a907f1114e1d58452891b13e4246448f89f2123a258c4f7096112b627b84ac895713dc25544af89ee12ba619c3a91865142627a85088a1b13d42864d3b874e34ea227c3ab089d34660ee8d1883e707640f94cc189f233020ccc1df033133261cb8cc88613076c1844675808619d26a1c0fd00ae084a0a7c14f0c971afc36d864a854b0a941074d418a82085232ec65d033534fe0b1818e8da7191c3694d3d8ad214c269dc05f0a8e0f4a69cc0dd01b2007a1d8c39d076134de00580c896772cec230845d16652cee59d846719111b163fb88e7064a211a153c39901aa0a9a347c1c10d8a05dc32cc68f0cb112760ae85e1087e127269ac5e906b1141e2768506877700e41dd4d338a82155a2e6c4ed0c5e140c2e68d318d7e1b6636d86d8864f0c9c3ed8329107d0c9e19883270fe934be01a80788c930e7401781250c920ec2693cd270ff534b61d583a508fd29064c58a4108be289a616cc1d162e117c6164d2b8752159c2984d29807a0a44064435b872a0d6a693c853064a23aa692c0450779348e68f8d2180a60852227c4f709f2113a68fc5450c510b060eb82c09a3b17a41ad46398d7218e2108c1db0a8208421aec39506b9346e1ca85e906b906560b181949a33159c04f82649a2f18ac2cb85fc9a2b072405d80fa9a270e64153424f83aa021c1274d1195c205345514d0f9a1e29dc0738ac89a1f03a40758a509a1b0c8c68688c506522362686c3230fd5342e020812e9a1307540468252851b076414681f48d271ae434941f3808a07ca683c105005a0bec2308cc319760492323c6b90c8d07d601e81f49a0b18342d346498d2a1a343244d03808a0322656c54719593406090817699ff150453e4ca9817602d46548057003d33f6339866099f729f43144cf98baa18a2340c08d04a103fe370868081f303fc0d080f899ef076402081f288ab045422a46918c6e1a4267ac3a700b203841e942c7803e32c4163831699e700f40644cf1812a0fd2677c4f90286007c0af81b88cf31bc433c417589da14140ba8ced8d7a33ae374865094fb17942f1853083e32d8c5d1821f14f903260ec81f0818b031400280c88427076c1094ce9812a0fda656c1db1959339e2b183f707e6005c2f5853099cb056424f442789f603842134ce3812a0fe2670c3950be218a2285c4f509ba142a66fc043077106662c78115059d065e0cb819d0331337617384670206049a66dc1e919b301b466bc6630c6f1b8c31b4cd5807604ba669c5e90c5133460b78126999f074417b827103d933360c280f3017d332e5f08299180133262e38149062d331e006800500f533162308105024d330e29a82fb03d933062e38149092132fe1d18579020a110a65ec1271977199c322c6cd0c891a0e2e986288c9b00fc1dc4303827a16c40a885d1026f193436186de82630e4409d85b30606174434186f10dad020e09b80070261020604180030101143e27a850e82170ea408543098a8208d4184805b0429042e2b3809f07ed04260858109037132e61cc82a4995305ec0c080b5037204240ed80c1003e05ec0c08ca8986b077c61a469789f6109a319c6330d2d32de0ec81f28d3f1b3c34f4675874a19d2339c6e10ce519d623c83bc85430e64150466f8cde1b8c33a466d8dc219b265ac1d903e932ce360863f8d9e18fa0a1c143028e007a658c1450282007a657c5e702ca12b2656c05f042931fe08682ce987301c403a801e864730e419783230fe930e647583210ff530d60868585059d30ce0b0816507f12da65b48c33186a0b846354c3385da0b546224b699872313416d8c7e8a47076c0098523042d07a60e881e896cf2d9c6198b6917060b5c61e4b6796ce0bb416a82e916e12da616d82f116d130de5ae82e517e930ce6198b67986e0b8417b8b66986f2de416e8c3698672dcc61982e518a11f3621b843908561f32655c0571953016c0dc4ca7807e0ef2652c03b0269) (ReplayFast.packedGroup 6 0x62406080e31282274c036c02700d938de2998e37133e263c4968949004e0f64072806d87621a440364e378a660bc401881eb0cd21a4c1d8894113a70f64514413388ae04ca4adc06f00d60f644e980e512b538d61cb8399042208d45004e33865221ca718c3971a1938be28f856e9c5b0a146fd4ddd8abe33a2418cddd106138ae025806e82ab00b40a6822b02a938a617289e69c4f0e541cb8399059a0b2c290800f042d27ae1ca839713d528b61ca8397144a37d44f349eb93d637d45164e258126099a711c395073238862b3809f04cd244648889b49c3f000c1de422f845e33da70ec0070779386e318866103d524461cb83991c3624441dc4e1b872e0e642a982109c330e541cb8df499b7039413c8cda9c2f0e541cb82cc9223000c2a082168f9b000433447c18f821f34488842f0f8938561cb83991c27151c02f82169baf05346eb4e11801a085a707c55f19c50eee1f183ba9c1b01ec705c00d0181382602a83d09c0f18440c683869c0b05bc2fb83869c070e541cc8561077a00141334e0188e6329a6ffc395072e04542c782d2807300e41dc4dfd894213a26f5c395073237aa6fdc395073235d26fcc6d30b3537de0c383809beb16141664df3852207d231dc63b0cc916b630585ac9be3160c30585aa9bdf063c0b888089bdb18441c24deb8126097a6f4c53f07a1189631285d89bcf1b1c3334de5872a0e5c1658007196d378e01c8de187ce0ee26efc60d0705377641a83250fd5083e1cb839900a6083a6edc38f0bbe186a6ecc8d106ce23ba6b7cd6f03d135de0ee81db054516262c6858898d7177c2ff4b25964a31ac17d8b7484af007c69c8256890f16c409e84868de312dc2ee862d038235dc1b986f09baf0094115853505e205560378cd703d50296052815502f137560ab85df068d374e31684b70585325625a83ed085a3252677c1c7086a33ba6e8c4c702f11bb61b686ec99db050c249481f8382056425c8ced1a89044e19481128b9b16542e6464b829212520a8c1c502a1044e09d864a8223044c08881b8903b130c26284b5103d12fe26184c5097e2072325c62f038a192a6e7c003001a031a1e4c0df079137360b1835c9b9717b42f885309b9303842144dc784e6263a6e2cb5d159609cc5e74dc3830604226e0cdb116cd36fe0498dbd8ac2098a68dc37d1a351f06216843b086e1f0268ec1631a3916a62c285a8841732cc077419981ba082c6894169833205a41654db7835e0c6a0ccc1991b6e0b326ddc56504c936e608d81bd02ed2a0e1728a829b6f16342564db5806a01ea6d9c6a70d8106561bd81949b5b13040e28dac9b6304341654daf8292124a6d6cd450de31bc42fe4ca98c5a32a26d5cd391a2536a61d583a90955369e2138d191b451abe007812e8d4b1abc35246ed82ae177c37681789b4b00ec05f4651898e194212bc25719712e760fc831f1739368e0708cb89b430a2c65c4d87872a361a6cfc04f00f136763788d449b3706a407e4d99821a04ca6cbc03719690f261e484289b2b1acc35e4cef819a03ba0b0c0b719dd057e0af8161003d364e0b381b88d471acc3514d1b82c6346a6c8c0e11a25363e56a8acd08062b3a6c6c23119ed362e2df86289b130fb42b9841e9b0f17b41ad85898b1218a214ec573053936160208cb49b0715ec28e4d819b02103c2038c149b03306c2028c249aff17c41ae4d7d8c6219840f64d7b8c6a35e635d85009aef131c31682c29aeb15841304ac384f22b0a6b9c205063206bc68946af8d5e121a325c5070c9605426b8c03f076d35be33586948cf319e431e45e18bc20fb424f4d6d99620c626b5c0cf084135a62f984b09acf2ac4561826b15a1359601d80c0859317b41644d6381a603f2164c16705920d7a32ecceb0cb91bb62ff86598cb21bb26b0c2c50625357e06a8d149abb014c1094d5b84260c6a6acc0d708520f9407e4d578c5a130c654cca9058535562a082129aa7072c2874d5181ae33342144d4f82ca12ba6a6c54707a1352e0d480f686930d241218cb889bf137c6724ced99da05e26a4c0d51971350660d840b15a9349e0198d23812a031a683c1cd0a1933fe01b8cb699cf07342874ce58396143266ec0d5199f095465c4ccd8a7e155a616cb3b18592e1e2028b8699873514654c5ff0de31b2435e404f809e01440dc46ef8002196a374c00d00f11b362ee86cc8dcf00dc06446e3822a163c16846e1807632a2163c397058d0a960ed82a48db7076c6a046d583b6348a0bac1c102e9140e317850282630ca4098449d89de12722f2c5e50c510c9e1938d268da3076c67f46cf83a2341a340c55b0d011b362778ce48d9700b466146c38a6a333a35cc03319991ade1d48ce68a0b00bc66e41e583a2079214ec3930539094e0ea825284a3075412842c389da1412101c1d3040507ae0e881ea83cf07440f341ed83a207b20ebc1d7058511061d18440878f0e7c1e3449f89de127a20fc4f3083d126e277849a83371b0c0cd46578d86195a346c6c30d6d1a2e346868a8cd71a3433540018d720002353c6cf0d4d1a6636786988d5f1b6c35746c98dd21b9a359c6e90d651a76374869c8cef1ba433b461b8de2186a31ac6f10c691ac637886b08d571bc435546a18de21a82342c6f10d091b1e36686d08d131b34344467f8daa19fa31dc6d50c7519f6371867c8a3b)) (q (ReplayFast.packedGroup 6 0x74c1ca8399057e227410081ff0cbe18c42ac808504cd126613482711bf6252a169c9a701160b4c51044818abe15ba1d7c29913b10e3602381eb03da086c13482711bd626ea1a3c29912dd0b4e1ca82d3071a25c416e88cf06860d1a1c6c2f511a90b4e4f782d3068e117c2338465025227244e08df1138d0d1e094896c85a70b741a18395072e230c023839911360bfc14c89cd072a0e5c46180470732226c0fc883306720ebc2aa88cc83370e5c46241338c1a0d1a045c08b026625246ff8395072e0e641658db1059a0054293858504ce26340cd82d3068f0a4c1c142d3934a26744b4845f072a189c1cc82930702063465789ab0902383c4d0849911ee2304122889683370e54293839904ce26344d68969008e266417c819b0532263a0cdc399113904ce70c808b026624446f9819b12a608ec6f242b98cda080a0cdc94505e638b44a580470732253414c889c8247011c1cc8122826726b46f98964824709b434a408b8572022c29b85351459022e4888a21024604cc4938a211222048c09989451bfe257c22f8105124200c41ca839705f615e40cd81eb011619a433386470d8e0494093859b0b3a06f41a3419b808e055610d894c8267261402381330b96066c169815504361a32169c395072e0bd41658e19000e00545098293018505566ff88e302aa00c41ca839703d619a4323812702de18e41698585148d066e0188dff072a0e5c23382fb033607ac33486670c8e1b1c2cd857505a60404668863883370bec2338031008e074c10d821d033609a41c686ca833703144eb816f0af237e466241339bfe04cc22f84671c3228fa099c0311bfe0e5c0cd852302660bec0f586690c8e15dc0b78cc51a1a27fa2bbc395072e18e416541338a4600c40f0804703ee0e541cb81550aee07ac33486470d26049c1d8816f07aa18e41698521026600cc7064639800e00540604577872a0e5c17789228a4718e4023419b83362492278c21f03d5066e1cb833705f60c740188dff043208fc0f584f10cd224fc34983b107ba28d2091ca21006224446ff804703360c7410e8523130638644c4812308ba15e40f586670d8e15da36fc395070602ec1c24523808e066c10e8a2100620bbc0f586670d8e258436f852291c7117c51d4523808e00c410e82ef03d6199433f852282ab04040aa4523808e087470b80e3008e149c2c2852313ba272414c826b05690d1e194834706da238a36fc4671c2e15d42bbc59b0b9638c21a3c5931bfe0ae41ca83970652238c4748157090212cc0bc864f0d0a0d1c6ea85770b39066e510891103361b7a493ce1912c913c617d81eb0cc21aa4082808b0af213c422049259c32291a36fc6df1309248e6fa8a048dbf37fc70c8031148e249451d808b85f6022c0f5468d872a0e5c6fa89dc871b275c491808a8337011c10d8219072e0cd44e6408b8af2118408283a3008e074c1c686610cd2199c35486470d8e11042218cc5024a166c2ce85b1027a177425e8159037a18ac2e883030dbe0124346819b0c62022c24f4911872a0e5c6d846cf8402093428e46958532218a348c1eb0c73086c10e89cc85670a641594523872a0e6471241338482155a094c39507321584712402b92b209cc4df40218056009c0108958805724dc015892682470bc417d8974808f26d41cb83991222084411882371c6a048c0948a21008e00c4013892c808f0e5c1cc8541042e003c0068003042208dc1188e15008e267c49689ad07b230d44c8813313320b5431c869101c603040c485228d231e9c0d18397073208440da823701f9148e1cb83990a46076c31081ab1356100c4d08e0f0abe12b42c185308c7324b40da81a301ea24f42a987b0826704bc0c3818b1292103c4d54047872e0e642a08217001e011c0018211043208dc70a853702660ba416b8e2713c627ac49789cb07b204bc0c38cdb129d04ce29b83970732084410c81eb0cd21a4c1cb8399042208dc4a08e1513a60e5c1cc8541042e003c001813307610de6473832911fd04a60918e35025228820aac1050d2904a61cb8399042208dc2a08217001e00340238003043238541bc8985006214dc17781eb0cd2191c31c81550d9e04940948103020a05bc34a8691125d1b3e0a689408d2b0e541cb8dff05a6161451f41558a6e0bbc4a083af02a91a464ad806b01c603021bcc3970732084411889a6824738d41cb83990a82085c00680470006084410c8237046238541bc81230a661a544cf892d12d20f64013814d08ce38ac34883b08d2b1a544a0814d13091a56299803105e207ac33486390c8e1a54071806b1252119c0928103020a24bc6ff893e8d2b14cc01882f103d619a431c8647128201bc4ad83d9018225fc0b784670251048e4ce893713a225ec29a82f1004a05340f586690c8e18e403580e301ca256406180c104d205bc3678123143a040c6ff89e686f338d41bc8a208d17021c04489bf1c4628621bcc3970732150410b800f001a011c0018211043208d411b82311c2a38dc09985331276009c4e983b100da1a54071866b0d160de449e82f103d524f64c780e512910de62c98395072e030c060826902de061c0f48dc1133226ac2fc8378927714cc496893b05e200c40f586690d260ec41eb893c9c6f14cc1cb83990a82085c007800d008e000c1088219046e08c470a81331c6e) (q (ReplayFast.packedGroup 6 0x15428249c781aa0a824e0c0d5137b072407e49b58126030a09ac189026926b61ae8dcd02d6031a4d5c0330185269602a83ce8dc30104064455583b61b820fdc57d03f50e361c6855484af35dc12b42c78a5a0b1a123c2e5048d0d1601483448a0718ac28149a18382374236ac62d1b5919461b38650841f083c36a4921897224824cfc39519a517860678d8882bb05742f041318c5e04c24a4c145129107f601881fc933300fc6f0468186da37520eac1d50d0126461458dbe931b035c214498989ee32ba39cc19d035203ea39bc7390e7e10c439b49838ea610ac3a7497f8e8e1da41b6870e92ef09dc1358be492eb1c54154872492e30e0c4b7c38b02c60d7a348c4610d2111e625083f887c700d423c83e3076d25b62e38dae92d314f4314496589a633924afc093011e32e24adc2c31b6610824aac1650959253e4a783dd07b6320a4a7ca9707ae2a4a4a5c059037125261038318883b033421a841c927f24fc4a2c94501ce03ac569494594ae03a453f493f984e24f654c80e515e5034e0e480d3037124ee49d82e305f6311249dcb3905ca2c6a497c92f05ca0b8c59a492f96320bec6204929847a33fa493c58905a1249627d80d70371129e04e84a707f1248e0498264839b073407d434982a606a41a4492182b207040bc445189f213dc522846908a11a4601682fb0d21247e14580c291ef33c451848e98b0a169a472c02d197a07aa36bc28119711aae35586d6903f18bc40f46cb83a21b2c67e868091c7061c6d248cf86be0e0a321cde703d518de31b8642919b062427148c78a4e15ba461c09304c5230646082d705d22792460c9f905ba2782227c46b089d22be08381d690cf106443344e5831613d427b847709c921de2b082648cdb13d427b847310ee19b2455c4f909f626dc69d8a2a846700d4119889f80a601fa021c0430779225e08682d0847308e467f487d89ee13ec678466d9c0213d40d281ad09ee19d433648778c1e1382433c04d0a760f1a348c5790d2233123e7c1c50c5e35143e5cd310ba1053e09e81c50c5a053c6a244519c3a1142272c60f09c91bbe2c282d08da7185416146cf89f213dc22a46918da6167214ec0cf05391a3618c82cc8ce313d427c84fb0ce21f3c21687ca8ce310ec27a84f909f610bc48f444f8b06113a336c18f09c511561d584548cd70a3c0f7465f851e3612329c55f07e5192e2f9816d06b9189e6c08d8e8b972a8458984051621169602f8d4c8a0713b426085950a0634c42e7459f833a352a2bbccf90aad0af62a082bc8a47148c17282e714b9148e52f82fb14cd141629f83ce868b09f41a2449985ee09f40f644658c220d1a1cec5e709510d1e2b082890add0d1617a8171197a07b2182c55f07ed0c062b383f885a7059425842bd860a0852125c5c70c9507f6014802514a907ee08382dd03ae07fc0f6419b84060ad433f8670826b00ec09a8155802a031a099c21b03d1049e4d3808b03f62884093813313de055416e82e312ed05564f78047072e066c17f8a010bae0ce2099c457060205544f7853700620e7422b8395026626245098103071a198433588cb03360d0c29189c88267011c1ca8399026625dc094896d06860d1c44d41338af614dc0188047072e040c09985550cc2199c07f86c70582166c17f85cb067227da099c1030af614dc01881330719055618085370062253c4a289550932259408181ed0af604ce33086690cce03fc32386c703ae14141b6859c824f28840fd8457134e022c0fe8133024e253c4a2815512c9049e09984570602092c33386c70cd2191c29b8031072a0e5c149898507020e0c0b785f7024e040c4f989df1a1a172c2cf4133872a04cc4b0424b8a6e00c4348804683fb269c5108537006207ec22b808b068a253c4a2810305c605544b282bd19760b4a0aac57b05c6040c1b085370062011c0aa8269051207b4125894a82ab011c0aa81fc868b07ec149824909060cde14983951c0d0c06367897105f627ca169c395072e07b40f5826904320e0c2d28336857b115c1ca8397024e05bc1c285a5067109261ca8dde83f707ec51042478a6a15ec0f582c103ff03fc33041fd805a14d40ff81ea83f70b4c4d3808b12c227bc0fd81fd08ca26120fec1fb130a290c23382e303fa14dc018824703d619843398a47031a011c0e983950c1e0e1c13489d905321a044718dfd145d091e023821b0aee27720fec1fd138507ee0fe81fb12da07f44de82e311a907fe1ca86690cce191c36381271c0a16720fec2871bd507ee0fd866d12e227cc17d89cb008e0e6414c889e83f719b40ff86cf06c207ec33686cf0a6e00c41ce862704d627720fdc1030a6e00c41ce804703a60e541cc857b04961b2c0f582690d1a07ec0fe81f9115e091c12486ee849715ec08186610cd2199c07f86470d8e0b040eb8505024a16742cd82ff06020d140de84cd0c5605e42e886d90ca507fe367853700620e7432f81ff04d625ba0ffc68d008e0e541cc887d10ce0af412581fe8d9f0b94171898883ff14dc018839d03a607e40ff8e1a8d1b0e541cb839911ca22ac12288768cdb0e54099465f84d2189a2bac1070ae9189e0f682bf0cc115de1ca818d0c1e0e122bac57d08850b4e1698a0e857f011c0e98395072e0e6446388cf113e0afc3674555808e07ac10d89ce85a70b4c4b04523808e) (ReplayFast.packedGroup 6 0x280e2f4835e9403280c50081b8839b352414581cc8b7316e42db85309a0331b4638845d18b1284e2e38a129867136c28441238392035c09180fa93fb18440c849bd802e0fe2091c9bd13fa035c68a898d0d2e13ec0e480a10c9a15a4707853f1b2e30cc4c48e09091634040dc8d2b024e061c4e18a0f024627624dec0d7137927f60e48d5892a727f44a9840b13f5392e0c880a1024d122e245805d07a1073606a81cc9ae30f546b8894e9c93150c3144dd99bb22402723c5a51a2539166bb801f1a72014c6894e438012004403e4e4191a20dc4480405987a2016434b4e3f8ac60fca509c14912da33044fc8a129ad7152453e4b278a9a29f2035c0e504f22c9c035485583a2087c02487cd8f9a0792421c1a11a251ff63fe885506da210a348c5350d21243e317890e888b16fc2224a638bce298a68ec5731ad511262f5844889b3179c26c4a558b8e29524fcc54713f11cf61be8d1c8aef13ec2bb42bf8e7a0afa71ecc8b15ee101464b4e3b881e102456f4e3988120ffc60a4e37990e38d62078af280ff0024008807e9c670ff46034aaf95620ff45574cd7881a103c60b4c6f81aa03d262ecae7170209cc5f34b2799ae0792591cb23165611745934c5798ae119c22f8c6e98af31742308c569c2f087c70b4155800e0552718c5790b3938ae53f8ba5043e2d92713cc1f18320f6453f4dd59baa309a712c857085a216a492ccfd1a9e03f44928d569c3b2a345bb821f1769386e54c8b91043e2f1a70bc04903d5375653f83dd18313366582814d16ed07ae0128cd903d5163e2c78dd49baf29fc60f8c3116ca300458a804b1bad3856408887f06d223ba65eccbd0fc938360048017018d382e0cf81af01ed381e12a816306f60d726f5c0a10529066e29d819a98c3101463047bf9bd61efa702cadf01ca2a2a6fec3ed15d937e60ee81d9052937c63df83730f4d37ae3bf836d0f5d37961b2836710291eb63d682c29bc3269412047cb8c5e1f2a0e7c63919a906160c281ce9b3723fc6cd87f69bbf0f3c4a74dd5822a114a6e8c7a70f7a0cbc3b94dbf806601ea4adc62d12b536ce0ce850c8d970a643654daf94d20f6c5c54dad8012005c0604d9b865e23424a2ca991b36319a49ec945127922be0018e0a8af715ec4574da5990e2bcc2028c92966708fc633490f8c56243a0cdc04d03352c662638b188e770bec39d48f1806200b45994813902623c41b6890e9b3b035c2124247804a091a52ecc8d05ca30fa4a7c94f14ba2a626cdc14d166d363e23f84e2858f25241634ced99a233b26c4c7350ece165c3b54cfd833e33f26c0cc93190e100c64d40918122023c0dc4d5d8f2610c43c64d5780b20f3a45bc2a9116d353e0ce8d9a96d7373c10b490396d6240c21588fc9a9b1d8c216875496ff0cbc41a497792ee2dfc1368b569a970dd446d49cb833e272a3f4c77305561fa2553c42d1aad112626b844889970ca426547cb954e16c43e54d439722086c5e3450788620f042838db31ad524ee21e86be8843033c2188420925f24ec29183db125d16460ed81d90481113622685909a6308a45374d17833e1242680c44d131100de67980c9006e03e267fc317062a05141094cfd835e03f24e5c1af01f5132e0e28aa71a6218bc4e54445888a12420bbc4cb02ed33c60ab83651a01336e0ed81df0629334e2c9847e92ab0dcc3ff4449889225520a3c491091a051c1e74cd187560e9c2464cbd9c66222265dc14906363304659c1df0756163c2984caf806601fa510c2e716dd220e5108882938f07740ed89c68ba316c42e84c8391620aac3d84c5f99ce221a45dc7bb055622ea36cc62d0db11e7e58084311091173e2cb862f0b9d1b6626184fe8b9f173c27f46bf8f3e10c43ce45cf8d7e1af436c86c90b9e185c68b4c45812e098a620c88b117e0aa442a4be582ba1a8e35185e08cb3033c210c13f084105de2fe865902ed2e36001800d0392031a5b6c8bb055221425b5c42d086e23e259ac26b17212c6e216895a963336746354b138fb60aa43f44421878216d42104b1190a60aa445e4b01908e0aa44584abb957610dc21588949577223c216888c8dab35746a14503838a140c2ca86170da9136626c8d4e954f18bc283482990522a9c3cd82a90f452a9e3c4882990520abc15688629053208c15588289543052418d4a97898a02a457a4485827e1212347c68f058527ce0e281c30f2524ee49d8b9316060b9c5b645238a4627ca543ca87154e09ac55d4a8784f209bc5a646a584de2aaa210c6a5084129ae13b827b1565299e13c8af294430efc4b641a7834e0c6a497c92f1441298e26884ae86a70d4c0dc4a5f8b660ca42e84a5d991e0f646434a5582920c6251fc03103d50ae615c8660946b003c03d47ad996603b23d2cc5515160f6462f452383c2148c53182e3150d19463168650854334ec67a82a08ef31de43b98329065e1e923bcc7ad11b20c843bc4a2d80b60852510cb8d16020b9c5b540bf812202fa50ec0950185284e371831a940b00cc4ef49ff94d22e441ee8b8893f3017c109466f8cde29a24f9c52314d527ae002800d00fd278e0298051063519be1118b48817f05fc05f42038cde080a4f0c31b0669277e048817f018d1b765348b8907b22e2a34cc5d10d321b724eec18b0105275e0c680c493a721b419787e4939716cc2e849c987ca)))) (q (q (ReplayFast.packedGroup 6 0x184c1298ca703ae11a451d42538c420d8430985f7049e269c0f68985148e0be40158021072a068c0d58961031e05c44038691147637fc23489ef1c060d0c4e1424f948e07b44c282f91be607ee0f6898506c2068c0d58def12c107b601580211a8e0e541cb8db113de07ec52382e106c218840f68a4283f700ac33a802083db17e430988da83af15e42308535005a16746f3838c82031e8c08089c2821f09a402387a3138614644ec410184d62762015c1d7130a043c0508101075a068c0d581ed141e063c015817113de38646ff8a4708fe2cec17c880a8057040408780a103ae07b45078e2d13860d0c01541ed872a068c0d5828f070227f41c1402b83ae261408780a1072a068c0d58a0f031e00aa0ebc1011c5a270c02383950732197c4888a0f13de0d0c4ec82991159043e0808df312c104061d68101021e258415f8126821f0404127860d134e26fc4f78395021e0b8c1c2898503161262087c9a702021e8c4e182730a6e00c40f686650cfe1e8c4e18273008e276410d82b28203093c4d389bf13de00c429b83950732283c087849913f60b7413e81ed0cc203fc33980870686094c0fd8d090a3628ec51781d70b0611ac250810108a5043e08789a7137e27bc507824f006214dc1d6839912c2049c4c889c3068609c40fd8a3b0b0611c42d5410f934e26fc4f78a0f05ba093c0188537075a0e642fb860b093225840938991071a270c333834304e21a240fd8377147605bc0878471194912662078a42849f291c4d389bf13de0b9402383950732274412789611322270c15f8a0f0686226a15fc395052637da127c395057e118c521824f13ce283a127c9bf13de00c41ca839909321984339824f13f7270c7108405145d093e023824f13b10afe4df89ef05ca00c429b89fb141e09f424c8661080a103c5178a431c46270c1a182bf03f611b451d49fb872a103c52189e7831637b24e8c9a7137e27bc1728537075a011c1ca8985024e119c081840f068a290c5078611070a05bc4ec821b11c926fe1ca83971c32291c4df82fb1b6226124dfcdff14763864523845d075a0e541cb8db1133b11fc46a489b875e226a4bdc2fb05ca26146d889ee92b32bac1eb8ae8926f13e46c544c9899233c20a4c1490b8e332418d8205067d126629a84988afb00d42be449f896a0fb424f48a98b82229e19f8318893f0b0c6ca849e900b0aac06580ee9007315c591463b96c618ec55246b3983a2b5c2058c2a8583041c160468b8c762e1c5c7463b8802102c5c242cb8abe0fe215cc52b0add0ac61588adb15be0ff456e42b1856231542008c528563102c63040af805207b431d80ae84cf3164636845f165109266608cac848716f418b408b8a7e0f842ab402b85be05c4403402193a20e64010802b1bf626fc359826d10c500ae010836113a2068c0d5839900560a1414889bf0d66256404589e71c322444512897b031e0be40b88802811725641b08047072a068c0d5839707320d0c45382ff13f608ec67b897b031e05c4402402b93a200ac359828b12b20e641ca86b31c4228642008a1a805726741348021072a0e6401589bf0ac20a2c13380150486022c4f34243872a0e5c165408b92b22744023821b00520b740f2808b01d2286a045c6650cfe0ac2015c99d06c20e541cc8243052a028404589e706860b7444d402193a2011c50487a3137e1acc01589370092088c124826905260a3c4ac802105722672124c9d114121e8c4df824904d61a2c4ce424993a2011c01589370446012450487a30d6626fc1248a250d1626740128e290572049a345c395034606ac32f8383070237cc4fe402b93a228243d186b3137e0e640158d97133a09ac431402b8f46011c0da826905260a3c4ac899d00561a2c01488a9009a285c34b89c89c530e541cb839910c236c471447a3851237ea015ce230142267401580290d16011c0da81a307322744359821b1152013450b87a313f6286c07d823f01d21e12454c9bf008e1acc10d82508f47388c3598a1b1cfa011c1cb839911521e8c17f80e90116279a73ec9c9036a1a5c02381b503460e5c1cc8e2301f61acc05088a901160bfc4f346b3808e0a644df46598ae61962321c045077118de14280c880df049431b806e8a330a6415c45138a6a190c71842b9810e094615c85130a22080e1018250857307a415c86610a3219cc12842b9857207a2356c6b30d59296e2d18530949f293c52d82e5149539ee29f83ca9cf313442844e6f806639ba73bc16d0be60d6a6d9c53f1c11345e28785bb1a2d26f64de85309ad3193401c80f894c705b46b445ef89a236cc53145eb8bd617bc298409d813a0fe273ac0d71a2939ce29e85bf0a6139c6691809519d2048c0614e6f812a007a047c08f012a1a5a2bec10f003d0b062be82c09cdb0a146de424f84f60d0c14c824e826714dc0994e6b808a32d2734c3970b7a18a2733c56b0a610c0604f83009cc7017c7314e658a9214c2655ccab042d398e2a383ce9cc301a403387708927170c2494dbb86a236ea728cd131ca20a8a72fc51f0aad39762c482cc81b3003406c82151a2539560858e5507ed396e2c585870c5139662df86290b1612524ebc29313ad395e182810b1cab036465c4e5388d20ed2728c0d904c9393e1408d2a9c9b141429f8d5700be344a695c23b03dd15fe2c0857f0c51) (ReplayFast.packedGroup 6 0x35cc16740a3884a1d54000876300261d2405183ab0752298c3af83ed0dfa10bc00c800b074e030c0608ccf09ba381c0d787570c3a12543ad843f1921029e1d48aee81470eac1d48a630ebe0fb437e842f01462bb400c800b19ca0302051c0a1015202ac388872703960652009c0010ec610943aa801300fa1daa009c01300021d8c37e84250eaa006400583a90bbe339438880c1037e02a4266836d00562bc432783ed0d0a0d246d4875e802700043b186fd084a1d5403e876b0386004a03ec6fd085e17ba009c4b3071e10943aa80cd09e60e9c1d483ab0bbe004c388815706da00ac32786850d6218d40ae81390ebe0d24258861d092a1d6c09e87048027177c25984250eaa10bc066880d09ba1d7c3ab83ed02ba1ad4358869f0d4e1b9420f86150145000637e84250eaa10bc1d483ab038e166425980010ebe298c3a4813f0ed618b42ef82c30d7a33ac36480130ece00ac38884d70eae16542fd402b815200aa009c0a7084a1d540ad841b0dfa10bc009800b074e153c2a887510e2e01f40338a9482b7166425986fd084a1d5421781c7027e1dac31682c30d760eac1d480010ebe298c3a480cd09e6256c6ed815b0ece05d43ad83c10a9e1d42125c3670e6905d62d78cd082b70e9c1d585b30b621d14125875a827f0eac1d480010ebe298c3a4838f09ee166425986fd038e10943aa842f019a13cc1cc89890bce135438886290eae02a40ab813f0ece18bc0ba811d0e0904fe73485bb0e8a1d6c09f8d7a814f166425986fd038e10943aa842f019a029c30a841f0d4235e2053c6fd084a1d542178599096603340e3869b014e104c000875f0032002c1d483ab05861eb435d86bd0d4233ac20e841f07b218643a8815b0ed626240608aee82b70eac1d48a630e9212cc015871109ae1d5c2a785cd0ecd029e21287550dfa033421781c70b3212cc34d80010ebe0ea41d580a90e22136426b82d30ed61d5c2ed862d05861af436480a387520eac20885fb08ba3242000c59909661bf40e384fd084a1d5421780cd0de60e6c24b83ed0d36105420880ab0146029c393856d0ed613843168dd30bba115c35d86bd093e1a8435886c902b6107420f849b0bf614e42b885790a66196c349800107860ec234dc69b0d3e1a8436086d3083d166621287550dfa10bc00c800b075232543af86910e22030454b4177824216640bb48258ebe1cd41b989208bdf1bf400c800b0752137c2f7871101821d7c0548dfc901b134c34847a38f461d6a405c36d18d5070e0e18704900f1d242ee87d794c61d7a212c3a70752038421247a38b763342390cc9f19161174651469182ca36a2344c6fd0e4e0aac397467999de19e414e466985ee2dba323ca6b1701021e32382f7010d191e3238b0705c22bea323c2df05f22dc2310c6070c51184e1f285830101182e1bd8d3e8bf3321c64e8467166d17d606b80fa8b07160c2d0c3e5199916762a185bb1c11128e25185f48b070f9402a83a70a7e272470480d703ae157c657807f139603ec73281d30346162c49b451b80aa32ba190c321107d14662ae8628849b093471b840d15d1054609d832902a11296067857316350d0e29b83428943171c65d4499967e2c141728b1c88e30bc41748c8088d70a7c6c9887687eb14c42b08cb886a70abc4294149998232cc0a4430d861a0d4a1f1c15f039206e407d80b119610eee2b08d48875f2e0413c8ae6871b36441c6411582f20454660438d82160a8a1bbc5a10a610d0e0188d6f07610cde1b988f2857f16f418d42b3916a0ab43da41ed8ac207b2127c0d701a20fda124cbb505322f82100c249040109362048e3484930ff42028af28403324c2058aee83db21dc13080971a25079e4fc8cad1b46332469d41d781ae1a5a0e9c5bb092106462b0828b1245018e03181910f0601a43b7419180ce01943eb4063904a1e7403187e682f3171c5504173849234ea0b8c563094a0fe20b4c3011b460fd2087c299105904062528e3e815f085410880571971021e04382e305ea30f2043cb3105ba2c7a016c2051a2500ae0ab836d02f100860168a0f0056008404389a7051e39aa043c02b004200b45078047072a068c0d580870c1a0e0c1c289d90526086c4b08029021e01340248a2912820f8c1dd84730321021e52381710a6a00b450787a3138605cc1ca81011486184419b838312c227641348087015e03a451b4101948e05c429a802d141e1e8c4e1804703a60e540d18397096614340eb81ed020221c4435872110d212d4126820103f221bc0f381690cc2360c4f74101805a040450741ed805a283c1ca81d70706068c259850d0f46270c01580210c4206ac1cc8861114609cc25a8961114200fc257855f1ce1075e0168a0f052625842068a3682e700b45078047072a068c1cc816f070a0e040b9850d14861e8c147860d1386269c4ec8a4702e20a6426288a282e700b4507839502de37b20b8c395072e25ea016c02b0042068c0d5836103da261401681fb03ae05c40b989611c02290a0fdc1931c02063a0ebc809005a07b44c282df1c3227ba094c8091bca2032016c1ed130a291c17c8361049e269c016853503ae07ec1c686690c8e00ac0108395194e04a42fc8a4308d228ec662825386da232a094c1291386011c1cc83af1149075e12789a703da261452382f906c200ac01086210bee)) (q (ReplayFast.packedGroup 6 0xd5c0d383a70eba054c3a184ef09761c3c1d8801b03b600243998703025e06f408d80a3161e0a6c584420b83be076c1058743045e0ccc09d422f8e661da41d8852f03b607743b285a70b2e304c5de829917d1082e10582bb0e65082e1d881df03b607745ed8bf505322eb20b7c7251bf21da40b786fb01761c3c1b9873282df1da40b7820b0e8d05be0718df9074e36b2065c41501961da4392874702de082e1b3873282df1c541f583b103b2076c0b782ad0df6075c3a9820b168a08a45368583177210645dd420b876207640ee829904362d3a0b7c1d91bf21c540ed8b9f16ba087c53c89991c6630320abc761038a1c0a065c15701961c9438787150762092c37d82ad03b2076c6fc841112ca104c20b8b61043e29ea065c72502ae0ec438a87690e1e1d8426180cb055a37e405d86fa81971da431681d903ba0a541d880a101761bec06581c70876082c1614157882a05bc0ab874682df10540b7897f0ed208bc00d81d90012107434386eb0e8e1d842ef86810c5a131c2fe841f0e660b9420d441f85ce1cca20ec657082a05bc4bf8769045e1c940ec81dd0ec237ac4d0441b825e2bfa117c72502de339c11744158ed2077c0ee835702c6105438744179c1e2e8220ac3b103be07741ab81630e2a069c3a181f902da0764392875d097a0a540b6875d0762076c7078415178a2e9c15686fb03ae0fb43a9441589ce339c6d64413800214bc29585251379069e0ef81db03ba0d641ab861d034d1046008800900f10f0e1128b4886cb0f0c1b2872306de1c321b2c36306ca1c221e1c71f0e620da4385406780ce01a437a40ed8a5e03b21d8cd770e590eae356849c875307640ee83a907562aa41378b4e875709ac13c8abc875307640ee8dc4874f077c0ee837b0271092e05d8df882db05b412543a5858a0d7a1cec0010b3e02dc0af439b8a8208dc690439186b60d5c2b288c281af035c07e438f8ba21aac2434349831202546b2430d923a206425e891a85a70b4c71c8c2507fa306a169cc211852100c60b4287800217b42f88e6484ab0db446d424b83be07742f9835e845f36b46fc4201829a29fa0f4c573084107361438dba837f16d40df41cb8b7a0c620e1c62d1a8906fe21f8484801710b40054195839202ec637417786560cc446c41758ae6141a0aec3ed0d99056e5b2815982b22b1413c8bd682b309ac1398ad2829f175c2d3413f827e089c1108b48827f2d9410e8ba4827b14dc51f413b8b7a0c5209cc16306ad04666658bb4811300c422e85128053074401480891af903be1008da5190a100457440ad9c7a02b4642840715d103b628585aa819f175c47440ad8806103c57740a9970208a4548407d84620852015c66f043634c200ec53703d1006630e85d880272cec6468b3f08be3282005c4b517c90006000800b074e0ea46ce400b80161d8c00c876b07520eac6a6801d0ebe298c4c4801309aa1d2438884b30eae07040568500803b002c6a6875507da0ea4649400b99ce000600e800b0ec6000400c856d0ed5000637e802b038e000439783a907561c9c34480ab100a19e431e82450d421d242f087d6801700643b5800b00fa1d52016c18b08fd00ae21a801d80161d5200cc02b0032002c6a6401980561d8c00c8711003a1a443af83a9001632543aa401d8bee00ac054849709c21d8c261862d003a03b435e80cf0d9204642ff85fb0e0a1cd40168d8881db00ac36c8762819f00ac3b184c30c5a00741d283ab0d7a1b2466985fa81531d7c0158763098618b400e84ff0d7a1b242ff83ab0752298c1258748805b0bb40a787a2805700646a98710803b0ea41d585df100d0066016801907560ea4016800b0eaa0074531874900021cbc06784cd037e02a4217802b0c9e1954350863f0d3e347407780ed082e0ab41ec87170aa61d42016c4cd074e0ea41d58763005a18b40e0898d0dfa02a421d86ed05861d2435e8a6319d62092016c763038218b426680010e5e0ea41d587551a9a0b0c35d86bd0d421b242f0875f14c6202c3a4401d8ebe1334000872f07da1b3435a86a70bc210bc00ccce70df9002e1d383a90845000639a800b000200743b58711084a1d5429683a707520dcc00c802d0ec604e421887510a9e33746c485a7071631ec20c8c7682730074005871107560ea400c8a630ebe05643b585dd005a1d8c3168373038205dc3ab84bd0d1e1bc408c85931a59006600080190a5204e409d82651a9104ee0e680008273007400587490ed61c4421287631a9a1942005c001003214a41d483ab00161d7c5318d490ada0992056c6bd19d6132439a400b803a1c440168763038210943aa84b900161d4421885010d7a1a742b6872707da02b420a400b8272184401684250eaa000400583a91a9a0fb46a4856d0aa618dc6108c790e4e09dc5c74139805a1d8c212875507523252016cce7000100760008d5f0a5215bc00080d5075213643af801d0e4e10943aa81c90732006429483ed054e352401682650e2e34dc39e8735061a078c4d1401d8a5215bc00080190a523524132852d003a0b3c39e40cd8c7e1b0416140a786160852051c13b072219746dc401387520eac1ce4001884a1d5437e852d003a002c1d483ab00021d8c009874914c61d7c1f680a3014e02a405587110e4e072c703837b02c60954305861d06ae0a8c14a822f196e) (q (ReplayFast.packedGroup 6 0x11dc6cc402f834a0bfc49481b7037e0b5414180f50502261c17f892905b200bc49880e5029a1dca140c28105fe06dc1ad8541046207bc65b8003000e084c66786ee86b70a042c282ff03660c74311831906460b3c0038551196d0a0e14082ff063a187c0d981ad0c4600f414681f5050632dc4bc835d04620b6418c8df513c90b560df828105fe24a418e861f036606b4311836105d60b544b9858506b600f40fa8283196e0d74118868c86b724ac0d2831d036e251c07a80e5090e1dca0dfc1a5063a0a0417f892907e6291430f81b7036613e40d6862309ee01046c6847709ca0c646cc835b093e0b5449884bd01ea254407287b50f561ebc3dc81bf0f6d12f61f98a4508ee13d427b88cc893f36341f98a4508ee0c7431181b30632139467b892909ea13dc4668935034a06dc07a895701ca15443bc428183660c74311828103ee0c642ec832285030bfc14081ef1b0a08c44dc82f312d50a0617f83f3148a127c17982db05da0a046c689b1136604340c58d0a850306dc4b58979046215041408cb71972000c109449f85fe06dc4dc8d8d046215044c58cb705d6000c50a86d704250bfe17f84c713520ba418e86230366127c18b83f3148a12f43078a10897b16141f98a450b5611dc4c3449f897a127a263c2ef135112f618e83f3148a30d427288c113260b544cd42ff94920bc44d4402f93ca0a344a84023804600bc013892a804725f4011893885830bfc16044b989f213ec25c407d8a8201f225cc53f07a512de0db81b3034a06b46868a008963211c19587f6890f06dc0d981a5035a121a1ecc94307b2288a24fc9a905de261a24ec94307b628e224dc035025d125627c84fb1cf5121e5008943029a261a242c963135209e44ed445f836e06cc0d281ad14010f7e34c83de88a70b8c4d443f388be13ec27b845307e628c2229c45308bf0ffc51c44538abe28c2220ca1f0d9e27a220dc54d06cd05e600286e882af00cc6cf40cb8daa2e34109407b96662a62033c10508be1102008c73300ce01ec20d80a303be006c00881d9001201e40ab848701961bdc37f871b092a0cbc19f8b5a81971214112833f0195055e03d845280cf153c03d8e430836019c229848680cf01ec38a80670e9d01ee2a8807a81970ec40ef81d903b6110c24d829916862edc1728baa80f701ec19c80110012032a03dc55303b6077c0bc849d0022002403d874f08361bec0ab80650e05055e05181df003607640048523090e04bc0c5818719ca1d943ac8a4f02ae1d8407487ca893b0044004831d0197032c2c8449b83be07640ee8bd9169a0b945f1448583be07640ed8484892b30c417282fb161a04bc0c38ac701ce2fda243c1df03b2121a221c1df03b230145ad82e517e5106e37d841b092a1544221441b8836154424a441b83be076c38a849d0836175c09d849b0e8512762a7849489370ec40ed8b9c892b028c2978d04890f29945418a74890b2e6c5a082e5175111760ef81d902362c5c58682e515f1114e37d844387620ab438a41338d4604ca217c1ab0346392a02ec05d1295098e04f856704c5109606f801e8843024c48f43e18abe14fc1f083b9000600141e883f9076e0ef4314441f847633da20ec1050885106e292855688332f1c53783dd17810fd644e88d111a6231432c88d68387177425b861b0d76070a1d5c1d10f9906fe1d581be800300041fa43e380020f8a1bbc00106ed105e0008daa882b00042be44138002296a208c0011cdd0fae00089bc877b00042f543b7800239ca1d4c0011c890586000816082bf00040af43a780022c9a1d2c0011ad50dfe00085b886f700046b64373800239921b3c0011ccd095e000825686cb00046e54363800234f21abc0010aa90cce00086d08607000467d42c7800229f215fc0011961050e00081428577000461c401f8002007a155c0010a610a86150826b15850a865ab826f15610a7600086830aca296a0f8c1d903ba056a0e0c1df03b60afa0aec1c103e104ce25d815c810f0d840434031806204ca0dec52f03790a6e0b383a4803b00c400e427f92ea0ec20e6c0930399092e02283b6848b000414b83b11a7107c63168b18837b170416341a787aa24ea0b7cda3054103b607681a702dd053e297814e81db06f439281c9034e005c29580bb0bea0fdc0f88627048a134c07642458a56072405d85f5002e0fdc0d380a306f607c431387610966028c1b087470ed2177c0ab8ca883e307640ed8de303e106f60d3852b037a091405d8d15049e092c4b2876084971d84076c0a30a5e006c0ec800919ca142c076818b077a114c61685cb0c761cec359424599ce1caa0dec7251cea10b43a941a781460ec41bf81a7037a091439241bd83be1cf43a341a7843200440ec81db03ba00240d38b4b1732087c03c8a70834f028c1bf87250e66078c09180a306c20ec43a9829d0cf619dc13f40a38762077415d824b034e09145e783b10496069c0de80a3002e14ac15586fb05361d8409183f70ea61364005875c834f069c39242c38e9a10b43a542bb8496069c39283630e650a6e05184df0379092e0ef81dd014634d43a3422f957209c455241bd834e06f4392420b8c5e0c0a0dec1df03ba028c69a83651c1a0ea20d3c56d0147028c0b7c2690571054e01288548197154c03d40a38196077c0ee87690e4a05bc105874702da) (ReplayFast.packedGroup 6 0x257c4d541738aa60b540b9414b829603da0dbc277014609a40db8561023a064424a8d1308cf06a4233449d855e1ec224ac1910ac20e64051854102a20aac0df8d4f02c60312243cc5105f62c82242c93706c511de1bf818e88d700fc0614467837e0aac29e820f0add0b1605182c488c3154c414445186ea24021d7c45110910e465bd826d16a109de1d7826d04ee0e444c88b58875f09dc5c0439184ee191a1aecdbd0ac207b404d812084ef04744c881b784ee06da08fc03300a6047a12fc2f31705047e46180930a3e047c12f42c586ca0d720dbc26b17cd059e0db8216812302440614121814615340df82aa823f028c00f821702ce0b141c8411d94d60eba08dc11b023a1dc4090876c823b047408f877c82371ddc3d4811b0f0110d608d87fe834f069c21a445f8c1208e222ac1a3036a03ea194c7650e060ca43a1445385de0bcc5cb441385de0bcc5c941a7834e104c44641a7834e10cc44a44358d7e1e82209c435111d033e20980ce88a30aa4459444f98022ddc10d8bb488832e4464e82e5188510fe5ba8bff04362eca210cd43184d0a861108227168d09ce6b380a105422d8c1398bd4859f07cc167441d877a12ba1fdc395050e0432171c49905f60b8c62343f39aba10cc21e885c87df034c6e743e3959a305c2008c1487c3050408b435992de0d6216dc3b719d90b0616d82c087b30b94278405b80b6015c07b40678af2019a0a8c54107360d9415585c1021904de3178a5f026e05421e7c6090add0f1e2a181d7079d017666c8a688047008c02e41578046055a1e2c0231c910e8e01183e0853b008c14e435b804639721abc02308d50d0e01185188677008c310430380460f8a17fc0231cb10b6601189268123008c04842d58046396a168c0230afd0af60118caa8503008c73440d38046034a11cc02312d1083e011899e83e7008c2c441d18046370a088c023022106fe0118d86809f008c02741b9804617920dbc0231a3d06ce011820e835b008c1ab41a5804633e20c7c0230605062e0118682821f008c670410980460422086c0230c5103de01181b8819f0dfc2ec406f90ae20ac42d884500162162020c02300ba0f3a011c0410046102c51c4041808221f4518802307fa28e2020ca39004613dc27d865307fa2572017c053046e3552011ca231bc606dc0d280fd019e01045118a391286008c4d4802503a200bc1f98a450ce219b42288a49147a14d41d1857900de258c01f887d194e28c423a8987020a275c2108a11138a156c04686c304e219840a9851d0c620f14455406f89ee13ec20086531461010651c80411286008c4d4802f075a14dc1f483bf1156385c073806f12c5033e27a84fb14721f0451c81b7034a03dc3268a2300df13dc27d83fd11ed01061ea8495093a28aa011c0cf08be008c067804119ee121a020c943004600bc4ed822d0fb1008e01180cf0366188c2ec8d0d04620c62011c02307e6291422780cf0366188c51e806f090e010467b83170aa212da037c02f09f213dc3f787f3087e1fc2011c943019e06dc0d981a5035a28041f98a45089e28f41f98a4508e6043423b8023019e115c017810f009208944c38487020a01ba087c0cf07e6291423b8473004604341688457074600bc27b84fb130e121c45581050c92012c09285170a2a144432086330d5218c432983c7083a0fbc51840cf8476033a086c3d5092a062a067ccb7000607cc20f83f3148a06dc0678d13021a063c087860f11d20b520c7c5d7021f06cc311810f0d9e27820c5c3d91455043e0178013133904360678cb7007a07cc20f83f3148a06cc27a84f9034a06b431184f7031e0cfc19a85d705020c6a067c1f303ee0cfc06783d91155033e017854f11a100be01782d9037e04340db8e4f047632e465b80031aaa26da017c9db03ee06dc68982d9021a08e4017823b03e500be0c5822305b206fc086841f019e00bc27c84f713e2115423f8e4f0476043c4e2428188aa363a11cc2d9021a08e44a1418b85b2043420f80cf005e13e427b818b13ea1154520418b85b2043420f8987005e11842338440821b00bc4f882ff130e04340df83f3148a062c19d894313520b644ee828319aa115c23a8a2309720a0451589b707b2087c15e433b837e00bc1f98a4505fe27c44c3810d0316126a17fc0cf14920bec4d442bd890a0d0a067c1bf07e6291430782d9005e033c4f841bf837e26a415e83f3148a0bfc23b8a1105ea261a17fc2d90bae00bc2d489f085a30fcc522847314450af65248a11037e0bdc4d44281846a0af20dfc1bf05b200bc11d81f3196e27a401e895109ee13ec329840513d906fe0df82d90c3e06b427b84fb05020d7411d81f3196e0014003803d05a21bbc2938967144e0fec2028a3285030b6411d828503dd06fe16c823b196e00f40f981bf05f2282c4ab84f709f6194c2028a0c837f0b6411d8cb7007a107c0f984f709f625f44a38653080a2602017c02f036e06cc0d281ad037e0b8416f82dd05020bfc50042818502262a17fc5d7135208ec19f41bf942200bc0db81b3034a06b40df8a0085b300bc22f41bf837e114c11d866a85ab0fcc52281b30c46183c2eb85a7067614846ad41bf9422261c01781bf05aa197c4cb42d5837e107c4d4428380061aba140ca07083e26ba0dfc3f3148a13941728a48805f00bc4ed40418082))))) (q (q (q (ReplayFast.packedGroup 6 0x339c0ac805b01f201844e5845502c200fc13481dd04c203442b0810d0376135c1db8b1316222db4193820b0305024e0398d6280b7016c134816119e600fc049854f0baa19340aa818d030e10bc1e781a482ab0284280812702a9070e389871d0e32057438340938126016a0aac5491c1a055208ec04f195d024e0b0833e80b7024c06a839902c209a413f803f00b6024c6a4803f04d2073404983bb01aa05846e7821480b70724058817f016e0a9c2a0805b0239060e45b884c82ab0fec0c78386812705841348cf3007e055401d8187018e024c04a81d7075e070c2a785070c2218242b48183004204320e1c16104d200fc0aa81870076031c04a81d71b9e193458089eb0a0a253a0aac161162609a413f8cf3014200fc0aa81c9016206340bf8d0716da26440e8854f0a96356458883af060a10740e18c410c1215a40c183a70219060e0b08d0716da09a413f84d7064e10b40c141c3838a00fc1b081c30c2e2a9a0e1c62f038a13b41078393055215cc0e1884e841f325445c41d19322058401f8155031a09a413f8cf301421934093834f0a92032c0e884770add07460b08d0716da157c0eb81d1027e1e7c6c0415582c209a413f803f02aa26441c1820e874f03f46f18126870728146a7434f9cbe155c22f856e821303c408482ba857b150415e42ff85a20b5423f42c9966a2fba146c2c9003d044620a8127022105f629f8492821f0e54086810f09e505861a785530c9a153401f8ce702fa0bfc0c681611c1226346ee89031b01058617f828d069e154c326803f030e063421780b102fa03c40798071047e08dc2a8826914aa058428e81231a1a260c59942ff869e09a40be8237054e264401f807513be0a6e7068155041f0084107417d99ce0d3c2a9864d04d215442a6803f01fa33f46a783ef08960c7411a82a7132212540e480b7016224944a7874f003e0bfc0be838306720e9c2b4851282fb0d9414d817c85ff1d3c01f836105fe123c1b1844709f512561348235054e26446a780fd007e12167068155041d112e67e80fd069e154c326828d04d2153401f85910482059c0e480b1031a061c4e080d701a22494182894f0fee0174135849482cf353c07e8cfd07de154c326854d0aa212141e8898d129e377422581910712352419985690a26059a225cce701420d841b2838b0a021834308836305aa112a242c54d0a460e2419984848a470d9408683b70b8e085c12e8d488a3f0d9449b44f99b2e03f46a78cfd07de00f427c89248a2f316463383dd15190a3601f828d069d13e60e48505011e031a1e7c343079d0d3e07c89cb04d2154411b82a7047e365c2a984f902b200fc1348d7506960c4c1bc834e89f309a411b82a71b2e13e44e481d704c6056227cc2691b2e378c28f895904f22e241eb8b8a89ef13dc27c83d704e503466de809b1bf6034407b40bf8142331c05f88e3024d02fe01980bf198e145c6df452180aa0f161e2810c8a3f299c5c8451d81620ae40b0451987161b7c058816084c3159413045178d72013a208c033012a10440a18111092113de27b826b04f22b0228ac0210a25055e01980bf02ad0f161e283d10b7e0d8a27cc4f904d609e455f426186a20982167c29b0705083e1c58381059e15a426b820e89530b442d3444b890612a4009844a83670a5c30481b2852f0a5c1d883990ad21824289c4d70219144642882af0f75003e006800e8a0f00fc281c269071514060aa8cd4842b0a5c1d88399021a344c26b8545042913fe14b83b107320dfc08644fb8fee23fc47e89010a0623ea27cc6a516a113de556826f16a513d607480eb149609ac52644f38bda0aaa007c003001d126649b85c305550b8e24c82e314422e5a278c3510705112e40b8917122a207c489425b852e0ec41cc825b06a2007c0868117088e112c2e444ef87320f1467a44e59a22295a226c3bd0899137e585826f154513765f0826f15c10b3e1c0838b059e280a26bc5c50b820aaa269c5630219133656f827916e913260f682a2893b1584155434f96ee09e4570415982b22acc1378b5884f718441c541d197c209ac5bb418396ea09ac5ef417d821a0d7c0f985c8829707440c1817d0295026e1a7809b10ed09b6304810c807f00fc134826d03dd09de1dd856e84db132424e8269007e32d40028e6d04ee1274264803f04d232d40028e6d04da09ec56244c9807e09a465a800504620a8c689856110ee06a409044c787ba31f207ec1a3036a03f225ec3430add12e62b785e305550de61bc87f6896f09a42a981ee893b00fc0fac26903e912565f68beb08062fc220bc343067615ba04bcd13082e06bc04b8d6104c9119e2338ae484ef09dc5f3446781d2039454740a78a8a029a228ca73029a2c2a1d4c1f7008e07cc187839186860aaa13bc26f15cd057e24e8846823b08540af82bf01ed003e00783a8807f09dc01f811d014609a41518d130ac2119c0c841b788a2204201fc495023a09dc13481b7007e257c25b41b7823a09dc24a81b704d2150425780c50972038414f8ddd12ee0e440db84bd04da0ff45aa44bd87fa2df225cc0a3197200040c88163037d12be05180d5095e000225bc0c31382031a257cd491a9e06fc0c84495823a09dc1348033092a0a8c15389b4892b12546a480f306af257c01983a90732028c1ab82bf0735127e2098b02892b) (ReplayFast.packedGroup 6 0x3034603820f87fa302a09ec185046e0a9c4c8823f00e201dc04d8219027a079c1178ce7041d08be01189bb04e2263a107c07100ee028c0e889028417008c5ad82711799079e0118b6304e22f5209ec64d0146008c60689cf16ba2fe45cf8c07064604f4330863303a227246ee8c0918160f5c43341d181e203cc4c681d702c210446d94185813609a40c28172839b0dbc1b88814830b08dc153835c82e7008c62e817304fa09d45a54173804608ba0b3c02315a609f45b24161931a075c6d9855f076d05661348dfb02b1057e2b482c70a25056e304855d0add026e2a8809a82ab2074186409b82aa154c134809b0ade157c326802304d2057c169409b8c2205542a9864d0046026c0588123060a0b4a04dc26902b6353c07e8155013612120afc18d04f5056e6738077047e026c6a4802f0046057c52a8db302b5057e134854d00ee008c0af856f0abe075c0b0890313a90586134856f0aba149c15c815501e203cc038810d0a3217220afc15500ee08fc011860d0c12057c01182691c1a0ca422181230e6e2ffa0afc0210a42056e4c68903184d055607c82691b2e05520acc0231376371c4a64155813602fa0a5c3e308160ff456740bf8046056a04dc26901362644153823703ba27040b3409b84d2008c07c8237054e098c6118ad30802309a04bc49f08260bc459c405d83e60dca02dc147035e1a5a022c4d7062d00fe66382408047016c008803f04d202fc02e85530a9e152c19f802319720a8c0d481af01ba1b6c14b83a9062e1874467402380ba154c02280bf00b6008c0078d2e804701742a9816104d200fc02d8011017e025c2a781d1008a197c01183e91a8e1424288893d013607dc098826b00b61eaa04dc02b0f11025e2a585610556154c1cc809700be0a7c0b9821506a2369a04bc3990992344c1b2893709dd017601f80450cbe02fc011805b00ba057c04b8da3197209cc72681a1041613dc6a3850c812f15840c28609068d017601f80450cbe02fc011805b0aa201741518273046a08dc102809a80bb154401f80bf00b60044134809700b602fc022805d001e36d202ec26900b6004405f854d0ac20aac0e6803f0aa2011432f8241040a017466f894e80bb00fc022865f0046016c1bc84cd1a1e1ec2022c0bf004600fc134814b1bc601142a9854f02c2340c02e815904d60cf2022c14b017e008c02d803f04d201140af82611a06368c65c82730342143c1054045817e016c0a58de30046154402282a3046208d4102827301372a1c27a8778808b09a401f805b002202fc2a88045012f08d4132815509910116134803f00b6004405f814b008a15342b082ab039a37241cc82d103e615446f180230482017410287f71a1a24bc266877108661fb2022c3990a9a158415581f3013615446958231008a092c2648d13012e06bc06e825a8297052c10781e702b3008c0ac41e780b600442a980bf1972037415186db0a960ea41348d2b0dce079c1f4426b852e0d1a107c26b017e0e6402d80110296152c2b082ab05a207cc2a982e3041d017602e827909c909ae25b814b817e008c02d8011007e09a40a5815f04c2368c65c82a31c9a06bc06e85411a661b6c1d484f71a56090a130c561030a18242784185873213fc11c8556829702fc011805b030a052c6d182a304e6393411b84f509ee1ec20a5c05b002202fc2a6856105560e6416a82d103e6061417f8013029507361cc8e4d01c2369c28f8e46830b15342a880bf0732016c008803f04d234ac6cb82310992344c1518d9104ba0d2c0d78e4d05560c4c16882d51a1a200c05f8399129e0bfc47d414b85c6235205fc05b04d220a42308c830fd21534011805b002200fc1348021017e197c0ac85611b7a35d46228261055600140068015021e24dc2e0814b025d02fe011805b04d202fc0ac84df1a56365c26e84e5029a09bc53940bf8ac236f46228263000a003466386970a0a0ee44a74023817e073401181578a9e0cfa011c269007e016c05f882912be0e640ab89d70a120614235801102be253c29f8e4d0046368a0e6c269007e016c05f882912be0e640ab816113ae14240c288e308d633cc008805d04d60aa42a583e9004611445f040238732026c2b081cd00460aac10a893719e90aa6134803f00b602fc414895f0732055c0b088e313ae1424288815f086e251205fc55100b600fc0088269055202fc11a82650992055415140bf84d200fc02d82a91be6257c4718553017e19342a88241040a0abc6d18e4d129e0de43fb8be104d60172157c269007e016c2a980bf055237cc120895f11c60e64326854d0022158443b81cd05560d2c49b82d105fe16941718d7111a10aa6134803f00b6154c05f864d0fd2320c4a782a911c6003404785048553264413482a9059234ac4a242a98aa6016c01f89d70a1222ec21b8c8284cb06bc1848d12841f20d415787a68417016c288843d08621eca0e8c05b06a61ef206cc2651ca2150406c41bb84d207ba0d9c1af1971060e6db8d1282af1ae40ab416182c20abc3ed416180b61dca0aac33904ba0d2c0a8c4d7063503ee2a88338817f365c6f180be81a30af4120405b80b6058401f826901a20e6406a89c7054e0eec07c80fb02a206cc0e4838681a3016c07c8de301a2153c0b0805b01f2184c134803713d636f427b8b0081a3058402d8269006e)) (q (ReplayFast.packedGroup 6 0x1fc4f583971aa2378c6cb8e5f1a66135c55d83f7067603d4169821b177e2adc2078bc882630e5c027854b0e4a057a097c94f10fd03b654e8b95045230ba06cccf31a6600aa034c219001203640fa821900d203e467e8037072e353c1f78cf31aaa00aa06cc54b00d233f407c8037072e353c1f7821919e609dc109802b805638aa034c06904ee00ba034c0090432365c09f833f089d002601b85bd072e01a40dc854904320a0423b80a304fe1814004406980d200da058c13f089d01a62de8397097900de673804f00d200dc3f288731112221c0988223026d00de10c8069064e013c3f28873067a222410c804f006e2d6c62f8137043e04c2034c219006e153c06c82a7009e218c439887f03f201a410c804f19ce108453788870c2610c40584009809e006c38f804f00121c040768709025e117209acdcf01f10476546822916ed03660ed82111a920eec0c380d8822b12040eb40cb873604f205bc5f5131a146c06b40b1931a220204dc56f0772179c00282ca812b31f454883db18e9022e1de856307d60fe4671858b001a382c0e983d080ef011c03b8225043a24b203bc0471266087c4ca407591120cc43f2406d8456087453740698fca01a4411404f837601d402780a302ce022c2b4807700da193404a80b701fa045c4c8853f022a079a036c0770116059c02780a300ea03f4036854f0a9602dc0af8991023901b603b80fd07aa022c0b3804f014601d4011826901c62d7453c854f0a9602dc036836301960b440f98b9f04ca304c10f8535186e07aa03bc16700ee026c32680b1045e079c0e88115931a377408a411788ee155a058c2a9013701dc045804f014601d404a822f0a9e152c0af811c8117059c027809b0116193405b8991016209840b3804f013602dc4c880b1011603f46a7853f124a0b140e48184816f0a9c2a084ae8163013c011809b02ce022c3268c07181a2d7403a8d49016226346ee820e816329e460683dd13f22e7c10f88468117026c07e8cfd1a9e059c02780a300ea008c13483d50a9e152c2578991058a02540f38185039202c405b80d30ade007c2af834301160454653812b023a07ec0c9846907c20c1c6eb4115804604d2045c09b01fa09a40b3804f1a9e152c2578991058a02540c2856f0686157c67e80d3016e028c058801f0392035c463807504e6153c011808b07a60b4c08a848903120b3408b406d804629e45ae808b13f201b410f8b9e823b0c9c19e820a813701d40b3829f055201dc117809b03a226346a4802f004609a4717856f0aae15740d28ce702c5026e079809b02390aa60b38999009e008c4e781d1131a377412541d182ce013c05189c900aa074214fc07702ce266407880f30066013c01180730a9e152c6ac8ddd049608bc0518269118e15bc2ae8343135a061428e83030b9101de0b380f3009e09a44c88077054d059e0b380948537229c19e4095809e025214bc1cd1011064e051839d032506361b4880882ff339c27340f58d16063455540419aae01040bf80f484e3240448388ed121a07a445f42078c5a330a0f8c841105e217c42e842b0cb1002e4198839107a209c005883a836f008c600417782ee06dc19687fa836f06dc46c402d89ce00b427041b786621faa0c6c68b155d056e71d8c6908162b8a049c29f184d013e049854f009e03e432680fd19fa353c2a48075004609a40ad83ef050204340d285bb07a2253c103418786fe0fea0b1c163184e10dc215885c82c704fc600412796c62e8c10e8bfe809f058c07980930a9e193403a8269070600cc05089eb195e031c0278187024d058e0db845501261524011856903e211da049c27102c601d41348297016202dc0e4818d02b615bc15c83470abe397c049801f059e0a6a14fcc2307fe30ba14bc50304e315a40b18297024633a41388d1b030e352413483830c22183403a8023067e0a7c67e80fd07de35541698ca708fa0a6c3718312853f378c169429b80ea008c19e832718062ffc1ff8bfc852f09a40b1827107060a6a138c07504d206444c8837d052e0a9c6e786da82c7058c0dbc347017d058e22a8609047202fc03a8455004607740af8270813706dc0b1809a84f336bc5c8427594e60f745f542739382032a138c33d064e3002137c37f06e609ae16885d884cb012c0248bb884b70e5c15584d703e633fa103c6c5180106ee03a81ba830b061409441f59a660a9a08fc53d0b9101d603a81f5023d06161ba836911e5047e03a823d01f1026e480836b11dd01d62a88074812b008c6074075830a047c03a809b01c6086401182690aa6153411a82a70c9a26446a782c500da079c04a8e150392035c6ee8135826a2d841fe8b5e826b008c1388bd307fa2f4204ac11f00ea154c32680231ba901b60118269181a2d745cf8a79180e01241ee853700da115c20483fd1822302c2d68135012a157c23c8c2c830b047c03a809b014609042a9854d03ee011c32684af1a9e33f44c882c5030a096c10383a902be011418b855f078e09864a78e4084b709a409e8e13129e38520c2ccfd095e1934051802304d230346038185075201142af820e830b2dac09ecd4f03ee011c0e489c10579047e07c80758aa201d203bc357023d01d60c280f100ea01c403b809b0146008c1348237054e2644326813d072e0c0c0e88d230496079c67389028497) (q (ReplayFast.packedGroup 6 0x355200dc009003602cc05c8073008200e42b5829301460afc19f804503b60c4a00dc0f9001215ac4e58073007201c406a801b005e07640a840718012010401c8d5f067e01c200dc0410b422634004856b0ada272c39c80730072035401780710636187426b81dd0036028c0a7835f06c2070c21082c309360b8c3a0870b02ba1cfa06ac0410b422634004856b0ada378c01c81991aee395c15380d5041a08541de84e7015902ee1138a7e80e700e41cb80090ad601cc02ec1df00b901ce00480730516352401c80b303be02e415f856b09ae010419f83190163150412d4073807201cc00481df0ad6135c1cb81f313960d9c2a08318810f05dc258883680e7002401c81df0ad6135c1cb807306e616340864073867e010601c800900e602e4059808701460afc020856b09ae02c411a831a816300241cb854d03e60d9a043c009052601ce020823f01f1010601c80090ad6010405c80b3052606f4051836709ae08241bd4041807203e40208071801215ac01789cb06260c640ef84d680c3336c1bd404f8ff223541978908807300242b680610aa6002401c80bb0a9a01cc0a1856b05160a4c1488d4901460d9c0278d4f01fa33f4120818502420b5416882171c2626342478d0d0506021c091404f8072002414980a3052215ac03085530c9a02e405980a100e203cc07882bb0222013c1db8126809f00e40798061046e00242a6829301460d9c1458d490522154c32680b30176050c0278db3131a00846ee81f305a204245b382ff01ae05d201cc0f900c2013c07189cb08aa02c42a98039046e15344d2821912062f1c6d28c27191e042c0c98bee81eb056c0dd840d15b502c603080710a9a154c4c683d1046e01cc0a180b103ba0ec41948118816300241b3816101170b5424840738aa20186004856d00e6002466e806103223522039c0f5064e050c03080f501620744004829301460a2c148856b042202e405980bb00e6333416d819b0116319a039c0a30012152c1b3807301fa0b440f98b67106901ce051804f01c6074c039828d0ff90746004828b052602ec0eb8e0f0c960742058c14300c200241488211016105b600e86650cfe0ada07ac0090ad6018414980a302860084137406181f2018405180090ad603d422a814304de0c9a07ac1431bc607a206cc047043a08844c7406981b2011a030c16d064e00240a1816d07360a3c6f181eb00c201a422a8549001215ac0a1871506ce0dfc135406981ea01a2030c54908aa00242b581f1131a01842ce810c81eb03d4113814a82db07ac6f1814302da354415881f193d60c120b6c0091bc615ac0a181f1030e005c0b683f9056107c6004856b1bc60e140a180091a2a093c15841eb9bc6050c2a7832703d32b8463381e7881631620e9cbdd175e2fe40c98613189507463fe8c4e83932ffc5fd840b159106ee0ad8c5a83732b8c2008c6482eb237446f842b02e9066e0f8885a830b154c32680090176153467382930516353c162881311fa31cc2638a9082eb237c46488a30cb223820b3c24d15ee326c2058c8a82c7002414980f8828703ec19a413584aa232a098cde5066d049e0a18490824713f4481827107ea130c2e788ff117a23ac48581e91209035e27e84eb097e325c6518bcb172a30bc5f886cb167902de42388b103f2239a045c4fd086e3892043c35b0252021c129827080ff00240eb898d016e157c0d185490baa043403080f901160a4c051406193d601fc1de83f88013013c0b181370011010610282a6801301040988009009e1534392812e8083339c09885530082013c3928123026a04c42a9854d001201044c680d700c2068c0934123809e058c09885530fca002444888750226223c2d98abb0f9e048c2628800826f274c444412786c60b1c49b411583720dda004c2770011044e3f38175111d032e29f8a55079501866338db3151a03e41ee864d18b10026673804f02c6221c08a8009030a1f940e2887f1112222c4318881121e049a004c0090a82032a004c185009e058c0208cbd026a013c0b181850fca0024030811302ce04dc0cd4009931a14fc0c280410012013c07c84f90482208a09bc137110d066e43c843710e904d655d8c66819700bc0658135042d064e14c819a830b00240278553104505d644884cb10e9059e44884371131044e08987e482c700240278551104504fe24c810c827b0e940d240d783ae17d406b81231a4d01060988551067204f411f854d0082028c097c39702bd01061cb85530a9a013c02083810bd221fc07c854d0aa635a46e78e0d1bbe0f144c64041809e07240918041025d04f66738131027a0e5c2a9854d047e013c07c813f0fca21b443f8887023a0e2c2808437086a2cb209fc04f03922494097cd69025d04f607d81318012013c4114127898612940ba8882823b2554445411390e62224089888681b3273410d8994818f309c60f83d7183101a621f82a1024d00de08e8c008013086401b8009018e036407c403780d2086401b8009018e33f41cb854b02be076c0ef833f0625031e6738131006601a40048037072e08640278de31b2e16842b4898d19d204f44f5807f113e2aec06384d709b20cec1698881110a0fb45e1821b171d04f610c8069001216844c68d97006e0e5c027854b02be076c394872b085a1082098c04f0012086401b80690262) (ReplayFast.packedGroup 6 0x43e2a98d9a81eb00f409b81230a9a090407a83d5007a008c7138cb51a1a000c52a83d081eb0024091855310fe1ec447e80230876309a05dc93f0f3901460048011064e02ec151825b0abe014205dc0090022158408781ec811f264405d8190807b145c047856d0ad600f40ad811900121dd43e387c50f92071407a82b1039201cc26184a70f161f3c120854d0c2e0a3c14282c51bb2081a047c517007a056c08c8009036e1e7201ec1190012030c01e82910482333442380f70f4900f608c803d0a2e023a061c2191a523872047c0230012023c151824910c9023e00889910322364405d81a7022500f608c800917f629dc5ff83dd0f82023c061803d1c3a09040aa41198012154c08c815b0392024e3c4807380e6049c2058092824f29441118ab48233154c088cd291c3a152c08882a3001230045468c67049203ac3c24111801200442b082ab0222045423280f4822b254c15881f301c504462b0800905160644062856f06fa07b40df81a902d6344c6de40fd9be21dfa07bc439086e1e4a078c09901ed02ee12e851509ae0d5418a402f805e211a045c17d05560edc04540939516088c5d9407397f62a241118bb080c7044408c405980b239ea000c073001200440918001022a152428780630342068c0498cb9105229dc07880fd04b501ce0048001022a0582000c54f024e045409180730012143c284854b1aa606840d18d47018a105c30e80bb08c2000429388c7042a30cc70f40bb97fe02ec687876e824f048c28781a3022a048c03980090a1e14242a58d5307d2068406284170392118409380010b8232b20b0c06300e62a3208ac123022a042c673850f1aa6142400881a3012607bc13d81728217339c0854119823220c2085cd53018903360668cee812715842a4837f0bb20a7404940bb9802080458a4037806e02ec01b822d0215056e6878e0517fd056611c82aa80db01b470e41558f1610ec42d410f89ae043a0a7c1b918d102be2a080ae828b135c18a41238032048c039814503c200dc00c812300e62a34004878318ce03ac600414b8046309a0a2c1ef16ed048e08a80198a9e006208cc1230fb5044608887eb064a2312085ca7f04562d92036c06d02b1024e2e9818f05a216aa00cc14f022a008c0858019023200643ed810b029606dc00c809300ca00243c440198216008c00c800902b500660a581ef021606dc00c81e302aa114c0498b05044a277423684751692051436e41198fb2002408c878682bb11cc1da414b80320084004801102c2062c2c086030b55051603b85a48217042c0db401980320514039814a828b006408ac109036d01de6608cad091a123c2a28a2c803301dc00c814a80ef06dc00cc019022a07bc0048076817702ec5344077802201dc2e98549028a16041c8414580ee062a08ac10b0012045441087d90f0e008c08c41158012008400c81ef022a018c53482e905de0b5c0ae41158032174c00480110042008c0a287df02c2152408a87dd0fc2130461741618ba600842d1834306e505760c582d115222984542834d112d051601181190f1100660a280190211056e7308a7e8233019453f4093953e0bc41798a690dc2298200cc1450c4a006408c802300120044086837f0abe024a0acc3c314d105562388b8105da2e5a0a8c48716e5051600481b70289053e08c814b8012051208cc86d0232208a07ac0f502b631520a2c0631519050e52e8b88824f344c414412386560c8208ec4d307f1046619587e482230cac18f87f4821712c4468410982ee1f6c5bf885281fb0e5c2de834281e703cc13140f995e6324c2038c9a81c70e3407140f181e2208a079cdc9021503c643983250fc9038e1808e771c41036622c8ca081af0564136817280c3135c03040d593f2151c0b740d380462d94569827d181d02e60f98314816700941ec40019aee0002029c22900a5026e0e6811c80f3157c04d407180460ad2034c0d900d100c6011803080d70f946d94029874200a2029c02500d5003e007800902f226ac029800901020f9c007854b0a9e0024008833d072e04bc2b785610abe0d0c18582a308c2025a029c009001e05e44d5800901020f9c1f2800f02f2152c2a7800900220144182855f1b92118412d8327039101461588097004601ca007c0090102153c0048071006601e4029805101020044007833d1152152c1b3400f8ad600240bc808100e200cc03c83c907ee0f9c00780a398b2318c1fe8c6680e30024040854f067e378c00480810a9e15ac0bc807107ee003c158409782960f8c610840515a1003e2b5800900220c9c26b83970102152c086825b001e0d9c2c0858b00f200d417f801302ee212a038c0090102153c0048081079201e401a856b0022152c1f28367085237240da825b05fe0b54193807080ff33241068cb280eb0bd417b8b2a80e701d441140719802099c022c2b31095010600480808073025c592402f8f620ab4458400999ce002200dc3bd02190026004856d0072006c020854f005e051467e8caf139500be00d854f001235a401c83970b7a04342a480730082090c0e0831b00fe043c1de8e63005e03e46a7804502c6253c2578d2902fe0554076806e805f006c01c8397001215240e083670b7a043403980410a9e090c03f86b7063635a44f18caf046600bc17f8d5f09d602b2022c19501a6)))) (q (q (ReplayFast.packedGroup 6 0x2fbc14c81d51926383c2af849705560b5416881f3193232742fc809a8077008c00e86610ce62a6402480270042002400880df127e00ec4c88bef053207541288c93010a28741a48e0f01820d9c0b283bd05aa12b206fc02302d903562bc81050c8a1b1c71881250b3618ac0a6838e816b08ec05a40cb8c0215a41688158813f08646c8809f0f822f1c1118a98813f00242878843005d01fe6c88e4c808b01143ce407d801e0002026c00f1666079c57040178a76013200ac0810001003600b855f0a820aac04c809f002a00340028cb902620b5428a811501b61ada02fc5a500be08c403e8d550002048c03b825900fd030e2d883c107bd02f62118429035e024205ac231047a0062058c009018a03ba02bce1300ae085a057c483019611fa04dc575197e2c72026c299009a080a041c4890a86161c2e440658136020c436403d807a019440d836b101d00f601e88928107352c14b40758aa6055a039c02310d901b672b855f1c220fda034c0c5007601ca00fcc6715c21004631400b8aa6003c0ab800b05260a2414780110ad6152c155801f00d201b40f980af0162135c0d98316803f003c49f8788801715b403a800b0022020c33a85530a96153c1b382d10356068c0fd801e8107154c008800b00ea003c00c81f7008e152c07a40758aa615ac00580110bae169c2c08126801715b4005406181061f4425d87d48087027c0b4400b8aa6003c005401f872e037c19389f68017002c2a980430a9e004419f801f05220a2c4578639039e01d42a5836700c20ecc0858d5500da20d2030c02105fd007e2a9854f02120cfc005815b01fa313a005c553001e039414582910086154c2b5854f00220cfc0058075006e20d2005c0b5017a142c06a817b0312007c00c806d054601841e4846f018633a409c8b670956002a072c553001e154c2a7833f021203940ad813b0f4d03962a9854f02120cfc021801119ee0a542a5836708920c041588475029e03e41ff8c6281ab04ac0a040ab81ca03a40734083898612d43e940438a9e010c2a9833e8087154c0078043050a349465b801900061b6c05580d507d1010e2a785530212003c02185090a1e354c0d081a3010603ac2748ca7051622bc325801907d2035465c8a130549010e2a785530212003c0088129194e010c0ad8075006e1e1a094c00f0ad600641f48cad13f2151c28a814902de0ef414584e1025105466e08074816714d405940cb8aba032a096c1dd0939046e0ef83a880ff01fc52a401f825a04ac00f40eb82b6046c07e8b2081d303ac0748a5881e3232c0c6886c8123024407882ca828307dc02381ac80eb01d40a0815104be2bfa0a8c2ed05d62c1a03ac15100ea2de417c8afc82830bbc17482f1166104ee6388c4f05f22ca2055c0ab199104de1cb83070685039e54080e715a904d67318427022904c612b8216800f001c51a40db81b610a2071c0e3052904a60568301052903860898e1281bb391c06e80e10799049e28a833c808b014402240a98152303a08cc11919022cfc16f8c468247044c4fc411982320be41738c3a82332c741708b2e81cb30a457a80e5153504562d28cc11c25044e6d18e63054504460888d411851044666b8acd08122b42085c2451971037e1ca80df026204a206fc1350251036e06d842480af015c21440d98852036c16540ab81563302065c6070b16128a061cdb118fe16346e6408f8e42030c231808e8187036464640b98c3a04fa055c58f0c961b8a04ec09d01560b8433440ab988e0b745cb409d990230ec1728b808123157c04e408f88b63222043c2cb09c602b2039c181012101961b4837511e9018e46c887110d2132c3f1405188ce03a40758a52808b2b2c60680e714f100660048011008a15442a68051003215ac1b38d0d0a2a135c2c683148033014402285510226006402285530aa21534085805100120044031894f00ca0e5c52a815f0196024c2b783f1021d019665e8779015610e45684063801200441bc839702be120404b4051808a090400c800900a215b4147829102b6018c6a980fc80c73134624840b15b10146022855300320024085815b1802008c28b879c808b0024008804500a200042b5837f00c50146022806500a2152c29f807280a30c9c1cb8009002201442b5836709ae02e2032c045064e0024008808f054601946668073929e021a032c0090022152c12d856b0001011600480450a9e01940e4851700e5024e73d83d1001a037c1658696808b00240228ccd00ca07244a7807382b601cc3c54065808a030c00488470fb61e2421c806515150116088815b0a96006400480110002143c28483670342068c68982d105aa07246808073008a0ac43c284cf06020922031c55100c60e5c09d81cb0282024a089c023026d043e34b842301be0f4201ec80106da21ea00cc03d00320e5c2de810f0bb1024e004801107f60b6200cc021007a15440898063022a00641498092822b00f42a880631801044e01e810f0aa2002400880631802044c08c82a30ac2061c1b98191022904662a78551001200bc41488350ad6017407b8b688227030c039410f8a9215440048011000203d616883668127056c0048092807b00f400480f5048237446f9893e81eb03d41ea8ccd129d03d607a803d001200440878087064e152c2b5836704b6135c28a858d0305) (ReplayFast.packedGroup 6 0x14001856f027e005c4c480c502ce00242af856f00420044000854d05560b542a98003027e005c4c480c505a2003c2a88611094e04840a880f102e632f462740178126036432940058abe337c1dc83b50ade001423e84d507f1005605f893f0f35003e00c801500120044000854d025e154c01080030ade04342ac855f0ac2171c0878059003a005c6a9850f033a0e2c6bf801b1bc6003a00dcd530161005e00e8553043200243e0801b061e052c6138c8f19262fbc5e3808d002d00762a986430169006e2a980090432309c6478c431722324c6338bef00460e7c16b808d002e2f1c11b83111532012c01283ab02062cdc66f806901dd006600a82fd000215342a9821900420024008856b0836135c28a82d503e60b4418b8949077a33040a2819f1bd202f411882370a1e1f0400c8a98802b002400880010a9a04bc17e85510aa60864010831d046a08ec25480150ad6106c26b851509420b540f9831b077a067c04980bd0a1e1f0403d8019988632745c88c99020e091a00ac009002200042a6812f0aa20084254823b047e154c001856f021a157c2b081370b8e043c02c835912e2003c6a98019013a01ca007c0c500ca025400a400b81721232000c0010012002c03a807c8007157425c40018042002400880030ad600ac30e80010a7e0d9c1de82d500520b2c0078005196e009a00cc7c1184d000600e801b0042000c2b5802b0ada00040048019005e00b401d8423006e383a01dc0a10f8233a460b8c210806240447e88f90f62071c31680cc805b000400180210ad600ac00d801d005e15b401680210852108c0d081af012200de2f98dd9181d00be149802d0852108c04c8171022100b604b81010221006600e801b0042000c2b5802b0c3a00042848d530a1e067c0d084290202006414980968033003c2b5856d0012004404b8da1115e355400c824b1bb2061c14d401d8036000c2b68009008200bc00e850f034232e46d08ccf0512376402887b0803b006c004802f1b92000c2b58e5500820084015856d0002004400e854906e60ef416a82d1006e00b414980ac806f000c2b6801b008200240178dc90f820074010856b005600441438dd918f90076004802f1a66027c423401b8002002400d80010c26007200dc081129d005601e838902e60112001c0010042002400880030ade00ac06586090bce181c28480151a521b840648483032e00140434015800615bc010802b0c0e142419985e91ca207b40048011022e14fc30e85e7000202044a780151c1e108c3e08e1b00dd005606b80ba8007008400483431cbe175400a40018042378c32180030a120ed426d801b000215bc01d8e5e80570024008810d04720dfc2ab401b8ad6190c0018509076a136c6a9864d0012378c0108011127e006c2a08d33019e069414387bf070a02a43c4401b8012378c326893f0c86009c001850f034210a428483b5099e136c6a9802b1a261e2c3cb87910f1a1dec3c2842b0265000e0048de30c9a24fc013804304d215b466f83b9076a000c22b801b0966394c0ae803700561e2c37c87930f2e09e407b86d9184e2cdc54c8af3178e327464c86bd05f601240298535020a33ac4f9834502a6029447240378ad6009c01080091a66355402e8dc905c61ec43c487c11cc22a6200dc56d004200240088047005600dc0768541014e006c03040478ada00243c587930f2e03dc2618c9a808700246f180270c9a24fc1d6802100020c7402180470aae34cc11c802b00f21e2c3c787930f2a108c1f9862f01861e32023cde30002008401d40439bc600040138021007625b419e8000804f009c010853f0aae000401dc5d50012004409e84bc805314fc02c805b0115009e29f8557001200441b3856d0ad6009c4fc80290032007401d83cb01260ef42bb8281008500ee2ab84a10076010e05b80468077175c2db8011034a0b540f9808b077a051c68b81af0d2e383c071802d011e11ec48a89190f86130c05540298a7e0ee41da80030a0a0f4422281af03620e8c34b4027873201fc06e82d500ed00764a783d50076007420f805f00310076010894f0a7e002400883d5003a158409682d505a207cc013807f01ba04d405c844d0085009e4ff8dd50046253c1ea8991022a00ac20c802700520f742058a56805307f40a18c89187e2a4c6468ae903ca041c02485350cc200a407f8c850af60d04710401d93fe00846ea8023129e14fc004801107aa044c04d802b0832009c13a8299087201c43cc867d06ce198c16881f3003a30fc54980b3191900ee4a783d5007627fc0338113013600ac20c802708720212033c3d5129e00ec010853f001200440968067127e26440c8851f01b900ee05a803b050a34ac000403b816a34a449f853f0aae008400480110136006433585d70baa06941fd834306e602bc02e82d5023200ea042c021001237544a7853f07aa07844788067022609d404d802b08320a64042409b822614fc09181150b4a038411a848b0912046c18b408583c20024008802300e21e6433e83670cc60b440f982e303c9019e09682d505fe0b440f982e30077004c3d440278042002400889ff1baa008c4a7853f077e321c54c80270a6e007433086670cca19cc354867f00762cdc042893f00e20a645f7812d05aa0b440f98c9905c632742fc80d500cd021601080231322)) (q (ReplayFast.packedGroup 4 0xb5400e854d0aa2154c00b82411bc601ac00380db006600d400982ff009e013200bc5a51b92015a00ac0030ad60014253802100020024008841b05a207cc16a801d001e15342a980b90116113408e8147033e00346638d9101a10016000800f0aa2154c002864d1a1a007a002c001001e154468680a28007000c284850f0342001421480150002067c0048d53018a003c2a885530042105c00b8527023e123c72980ee802f000c28781a1000a10a400a80010012354c06285530ade30cc1da80ee802b157c3298e790add001600080030a12007428781a1033e003c2a685510aa600840048011082e020c002855f0ade022c2688016800b1a5c09a8de08007000400e800f000215342a88553043200840048011000a000c08680150b92016416a81f305a2231c21185f70f8200645c88c99190e327422080888033193466f83b5007211f4031861101a500560108009002200042a68003021a001400785530172158400c84230f82006c3268de30029006e00d894f029621fa00dc39b0546052c00d8bef0d2a2f1a00dc0c710fd00660108009002200042a68003021a02e42b080050aa6026c1208de300aa36fc0774005800215342a98021001200442af80051a32098c1b2813f01ba03ca002c0010aa6008400480110a9a157c15582d505a2) (q (ReplayFast.packedGroup 2 0x1e00080090022000c20d8005001e1534003801d00420b540f982d10a12154c3e08013048201b41da8d80802700746f1839b18ce2e446138c99193a310c5e38c87006207fc160400780420004001800f000d001600a80050002000c00e800f0a9a154c0108009000e0c14036803e800f0024008841b05a2) (ReplayFast.packedGroup 1 0x4001800f01f5000e000854d0aa600840048011000615ac20d801d05aa07cc16880050026001c05c844d001600a408e800d007d004e23d8cdf08f9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19976 : (runProg 6 (evenMask 217) (s19976,get4 s19976 0) p19976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h88 h90 h96 h102 h108 h114 h116 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u118 (R u116 Z2886 116) 118) 120)
  have u128 := (R u120 (R u118 (R u116 Z2896 116) 118) 120)
  have u104 := (R u120 (R u118 (R u116 Z2897 116) 118) 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19976 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5078,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R Z6474 u44 44) u108 108),Z935,Z935⟩,⟨(R u38 Z1928 38),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u118 Z3208 118)⟩,⟨⟨(R Z192 u76 76),(R (R Z5365 u32 32) u96 96),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1107,(R Z6802 u88 88),Z1107,Z1107⟩,⟨Z2187,(R (R Z7726 u44 44) u108 108),Z2187,Z2187⟩,Z3553⟩,⟨⟨Z406,(R (R Z5716 u32 32) u96 96),Z406,Z406⟩,⟨Z1356,Z7044,Z1356,Z1356⟩,(R Z2476 u44 44),(R Z4058 u76 76)⟩,⟨⟨Z708,Z6140,Z708,Z708⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z7243 u44 44) u108 108),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u113 Z2943 113),Z4761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5194 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z975,(R (R Z6550 u44 44) u108 108),Z975,Z975⟩,⟨Z2002,(R (R Z7539 u88 88) u104 104),Z2002,Z2002⟩,(R u127 Z3256 127)⟩,⟨⟨Z247,(R Z5426 u90 90),Z247,Z247⟩,⟨(R Z1176 u88 88),(R Z6887 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2326,(R (R Z7836 u44 44) u108 108),Z2326,Z2326⟩,Z3680⟩,⟨⟨Z478,Z5879,Z478,Z478⟩,⟨Z1397,Z7107,Z1397,Z1397⟩,(R u113 Z2531 113),(R Z4259 u90 90)⟩,⟨⟨(R u79 Z744 79),Z6202,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7312 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2992,Z4795⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5243,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),Z6672,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2107,Z7604,Z2107,Z2107⟩,Z3412⟩,⟨⟨(R Z295 u102 102),Z5489,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1259,Z6937,Z1259,Z1259⟩,Z2360,Z3761⟩,⟨⟨(R u79 Z550 79),(R (R Z6010 u44 44) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R Z7174 u88 88),Z1447,Z1447⟩,(R u116 (R u113 Z2624 113) 116),(R Z4418 u90 90)⟩,⟨⟨(R u15 Z762 15),Z6326,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1770,(R (R Z7357 u44 44) u108 108),Z1770,Z1770⟩,(R u127 Z3057 127),Z4860⟩⟩,⟨⟨⟨Z141,(R Z5313 u90 90),Z141,Z141⟩,⟨Z1071,(R (R Z6743 u44 44) u108 108),Z1071,Z1071⟩,⟨Z2146,(R Z7660 u104 104),Z2146,Z2146⟩,Z3488⟩,⟨⟨(R u79 Z346 79),(R Z5573 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1295,(R (R Z6977 u44 44) u108 108),Z1295,Z1295⟩,(R Z2395 u102 102),Z3866⟩,⟨⟨(R u79 Z646 79),(R (R Z6082 u44 44) u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R Z7207 u88 88),Z1500,Z1500⟩,(R u118 (R u113 Z2733 113) 118),(R (R Z4538 u32 32) u96 96)⟩,⟨⟨Z864,Z6404,Z864,Z864⟩,⟨(R u116 Z1847 116),(R (R Z7429 u44 44) u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u63 Z3140 63),(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z6494,Z952,Z952⟩,⟨(R u38 Z1935 38),(R Z7513 u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u118 Z3212 118)⟩,⟨⟨(R u1 Z201 1),(R (R Z5371 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u118 Z1111 118),Z6819,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2229,(R (R Z7754 u44 44) u108 108),Z2229,Z2229⟩,Z3602⟩,⟨⟨(R u65 Z434 65),(R (R Z5736 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z7057,Z1375,Z1375⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z4126⟩,⟨⟨Z715,Z6166,Z715,Z715⟩,⟨(R Z1551 u90 90),(R (R Z7252 u44 44) u108 108),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u113 Z2953 113),(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5211 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R (R Z6582 u44 44) u108 108),Z982,Z982⟩,⟨(R (R Z2028 u104 104) u119 119),(R (R Z7548 u88 88) u104 104),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩,⟨⟨(R u38 Z262 38),(R (R Z5432 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1183,Z6906,Z1183,Z1183⟩,Z2342,Z3697⟩,⟨⟨Z485,Z5958,Z485,Z485⟩,⟨Z1404,(R (R Z7113 u44 44) u108 108),Z1404,Z1404⟩,(R u113 Z2535 113),Z4282⟩,⟨⟨(R u79 Z748 79),(R (R Z6216 u44 44) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7319 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3015 u90 90) u114 114),(R Z4819 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5260 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1032,(R (R Z6688 u44 44) u108 108),Z1032,Z1032⟩,⟨Z2115,Z7633,Z2115,Z2115⟩,Z3420⟩,⟨⟨(R Z299 u102 102),(R Z5517 u90 90),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1280,(R Z6947 u88 88),Z1280,Z1280⟩,(R u38 Z2366 38),Z3773⟩,⟨⟨(R u79 Z557 79),Z6034,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R (R Z7183 u44 44) u108 108),Z1471,Z1471⟩,(R u120 (R u116 Z2678 116) 120),(R (R Z4472 u32 32) u96 96)⟩,⟨⟨(R u79 Z786 79),Z6346,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1798,(R Z7379 u104 104),Z1798,Z1798⟩,Z3068,Z4867⟩⟩,⟨⟨⟨Z161,(R Z5327 u90 90),Z161,Z161⟩,⟨Z1076,(R (R Z6759 u44 44) u108 108),Z1076,Z1076⟩,⟨Z2167,(R Z7669 u104 104),Z2167,Z2167⟩,Z3495⟩,⟨⟨Z369,(R (R Z5601 u32 32) u96 96),Z369,Z369⟩,⟨Z1299,(R (R Z6996 u44 44) u108 108),Z1299,Z1299⟩,(R Z2399 u102 102),Z3875⟩,⟨⟨(R u79 Z657 79),Z6102,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1508,Z7216,Z1508,Z1508⟩,(R u120 (R u118 Z2781 118) 120),(R (R Z4550 u32 32) u96 96)⟩,⟨⟨Z887,Z6412,Z887,Z887⟩,⟨(R (R Z1866 u104 104) u108 108),Z7443,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u127 Z3154 127),(R (R (R Z4955 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5138 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z965,(R (R Z6516 u44 44) u108 108),Z965,Z965⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z7518 u88 88),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,(R u118 Z3223 118)⟩,⟨⟨(R u65 Z225 65),Z5380,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1121 118),(R (R Z6834 u44 44) u108 108),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R Z2238 u108 108),(R Z7797 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3633⟩,⟨⟨(R u65 Z447 65),Z5764,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,(R Z7085 u88 88),Z1387,Z1387⟩,(R u49 Z2509 49),(R (R Z4148 u32 32) u96 96)⟩,⟨⟨Z719,Z6182,Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7273 u44 44) u104 104) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2961,Z4779⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5222 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1000 116),(R (R Z6612 u44 44) u108 108),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2035,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2035,Z2035⟩,Z3317⟩,⟨⟨Z275,(R (R Z5454 u32 32) u96 96),Z275,Z275⟩,⟨(R Z1203 u32 32),(R Z6910 u104 104),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2347,Z3733⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5980,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1414,Z7127,Z1414,Z1414⟩,(R (R u113 Z2540 113) u114 114),(R Z4374 u90 90)⟩,⟨⟨(R u79 Z752 79),Z6244,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1736,Z7333,Z1736,Z1736⟩,(R u63 Z3024 63),(R (R Z4849 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5264 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,Z6719,Z1046,Z1046⟩,⟨Z2131,Z7642,Z2131,Z2131⟩,Z3452⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5532 u32 32) u90 90) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),(R (R Z6952 u88 88) u104 104),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2377,Z3847⟩,⟨⟨(R Z590 u44 44),Z6052,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1482,Z7192,Z1482,Z1482⟩,(R u120 (R u116 Z2691 116) 120),(R (R Z4516 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6362 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R Z7401 u88 88),Z1815,Z1815⟩,(R (R Z3096 u44 44) u52 52),Z4894⟩⟩,⟨⟨⟨Z173,(R Z5336 u90 90),Z173,Z173⟩,⟨Z1081,(R Z6779 u88 88),Z1081,Z1081⟩,⟨Z2172,(R (R Z7681 u44 44) u108 108),Z2172,Z2172⟩,Z3501⟩,⟨⟨Z380,(R (R Z5659 u32 32) u96 96),Z380,Z380⟩,⟨Z1303,Z7012,Z1303,Z1303⟩,(R u63 (R u15 Z2420 15) 63),Z3881⟩,⟨⟨Z688,Z6118,Z688,Z688⟩,⟨Z1518,Z7226,Z1518,Z1518⟩,(R u63 Z2820 63),(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R Z913 u114 114),(R (R Z6432 u44 44) u108 108),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1911,(R (R Z7479 u44 44) u108 108),Z1911,Z1911⟩,(R u127 Z3165 127),(R (R Z4973 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5153,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z6538,Z970,Z970⟩,⟨Z1978,(R (R (R Z7526 u44 44) u88 88) u108 108),Z1978,Z1978⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z233 65),Z5413,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,(R (R (R Z6864 u44 44) u104 104) u108 108),Z1130,Z1130⟩,⟨Z2300,(R (R (R Z7818 u44 44) u104 104) u108 108),Z2300,Z2300⟩,Z3656⟩,⟨⟨Z459,Z5773,Z459,Z459⟩,⟨Z1392,Z7098,Z1392,Z1392⟩,(R u49 Z2514 49),Z4238⟩,⟨⟨Z723,Z6190,Z723,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7293 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2984,Z4784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5227 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1010,(R (R (R Z6636 u44 44) u104 104) u108 108),Z1010,Z1010⟩,⟨(R u38 Z2043 38),(R Z7581 u104 104),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3357⟩,⟨⟨Z285,(R (R Z5459 u32 32) u96 96),Z285,Z285⟩,⟨Z1235,(R Z6932 u88 88),Z1235,Z1235⟩,Z2352,Z3756⟩,⟨⟨Z512,Z5992,Z512,Z512⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z7157 u104 104),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u49 Z2606 49),(R Z4390 u90 90)⟩,⟨⟨(R u79 Z757 79),Z6292,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1761 u102 102) u114 114),Z7344,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R u127 Z3049 127),(R (R Z4854 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5272,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1053,Z6727,Z1053,Z1053⟩,⟨Z2141,(R (R Z7647 u44 44) u108 108),Z2141,Z2141⟩,Z3458⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1291,Z6971,Z1291,Z1291⟩,Z2384,Z3860⟩,⟨⟨(R u15 Z622 15),Z6062,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,(R (R Z7197 u44 44) u108 108),Z1495,Z1495⟩,Z2700,(R (R Z4530 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1822,Z7411,Z1822,Z1822⟩,(R (R Z3120 u108 108) u128 128),(R (R Z4923 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5348,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1088,(R Z6795 u88 88),Z1088,Z1088⟩,⟨Z2182,(R Z7705 u104 104),Z2182,Z2182⟩,Z3536⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5709 u32 32) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1307,(R Z7039 u88 88),Z1307,Z1307⟩,(R u127 (R u79 Z2446 79) 127),Z3983⟩,⟨⟨Z695,Z6128,Z695,Z695⟩,⟨(R Z1526 u32 32),Z7237,(R Z1526 u32 32),(R Z1526 u32 32)⟩,(R u49 Z2920 49),(R Z4749 u76 76)⟩,⟨⟨Z922,Z6452,Z922,Z922⟩,⟨(R Z1922 u102 102),(R Z7501 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3196,(R (R (R Z5005 u32 32) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5088 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R (R Z6476 u44 44) u108 108),Z940,Z940⟩,⟨(R u38 Z1929 38),(R Z7508 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3209⟩,⟨⟨(R Z193 u76 76),(R (R Z5367 u32 32) u96 96),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1108,(R Z6805 u88 88),Z1108,Z1108⟩,⟨(R Z2188 u108 108),(R (R Z7736 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3572⟩,⟨⟨(R u1 Z414 1),(R (R Z5728 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z7046 u104 104),Z1366,Z1366⟩,(R Z2477 u44 44),(R (R (R Z4078 u32 32) u76 76) u96 96)⟩,⟨⟨Z709,Z6146,Z709,Z709⟩,⟨(R (R Z1548 u90 90) u96 96),Z7247,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u113 Z2946 113),Z4768⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5197 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R (R Z6552 u44 44) u108 108),Z976,Z976⟩,⟨(R (R Z2024 u104 104) u119 119),(R (R (R Z7541 u44 44) u88 88) u108 108),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u38 Z251 38),(R Z5427 u90 90),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z6896 u44 44) u108 108),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2327,(R (R Z7845 u44 44) u108 108),Z2327,Z2327⟩,Z3682⟩,⟨⟨Z480,(R Z5899 u88 88),Z480,Z480⟩,⟨Z1398,Z7108,Z1398,Z1398⟩,(R u113 Z2532 113),Z4266⟩,⟨⟨(R u79 Z745 79),Z6204,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7313 u88 88) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2994,(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5247 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z6674 u44 44) u108 108),Z1023,Z1023⟩,⟨Z2108,(R (R (R Z7613 u44 44) u104 104) u108 108),Z2108,Z2108⟩,Z3413⟩,⟨⟨(R Z296 u102 102),(R Z5509 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1260,(R Z6939 u104 104),Z1260,Z1260⟩,(R u38 Z2362 38),Z3763⟩,⟨⟨(R u79 Z551 79),(R (R Z6012 u44 44) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z7176,Z1452,Z1452⟩,(R u113 Z2634 113),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u15 Z763 15),(R (R Z6330 u44 44) u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1772,(R Z7370 u104 104),Z1772,Z1772⟩,(R u127 Z3061 127),Z4861⟩⟩,⟨⟨⟨Z158,(R (R Z5316 u32 32) u96 96),Z158,Z158⟩,⟨Z1072,Z6747,Z1072,Z1072⟩,⟨Z2153,(R (R Z7662 u44 44) u108 108),Z2153,Z2153⟩,Z3489⟩,⟨⟨Z353,(R (R Z5587 u32 32) u96 96),Z353,Z353⟩,⟨Z1296,Z6978,Z1296,Z1296⟩,(R Z2396 u102 102),Z3868⟩,⟨⟨(R u79 Z647 79),(R (R Z6084 u44 44) u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1505,(R (R Z7208 u88 88) u104 104),Z1505,Z1505⟩,(R u113 Z2743 113),(R (R Z4540 u32 32) u96 96)⟩,⟨⟨Z875,Z6406,Z875,Z875⟩,⟨Z1848,Z7433,Z1848,Z1848⟩,(R u127 Z3151 127),(R (R Z4938 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5108 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z6496,Z960,Z960⟩,⟨(R u38 Z1937 38),(R Z7514 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u118 Z3220 118)⟩,⟨⟨(R u1 Z207 1),(R (R Z5372 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u118 Z1112 118),(R Z6822 u104 104),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2230,(R (R Z7759 u44 44) u108 108),Z2230,Z2230⟩,Z3604⟩,⟨⟨(R u65 Z437 65),(R (R Z5741 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R Z7077 u44 44) u108 108),Z1376,Z1376⟩,(R (R Z2503 u108 108) u128 128),(R Z4134 u90 90)⟩,⟨⟨Z716,Z6168,Z716,Z716⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7260 u44 44) u108 108),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u113 Z2955 113),Z4774⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5212,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R (R Z6584 u44 44) u108 108),Z984,Z984⟩,⟨(R u38 Z2031 38),(R (R Z7551 u88 88) u104 104),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u38 Z263 38),Z5436,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1185,Z6907,Z1185,Z1185⟩,Z2343,Z3716⟩,⟨⟨Z492,Z5960,Z492,Z492⟩,⟨Z1408,Z7117,Z1408,Z1408⟩,(R u113 Z2536 113),Z4298⟩,⟨⟨(R u79 Z749 79),Z6218,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7320,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3016 u90 90) u114 114),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5261 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,Z6714,Z1037,Z1037⟩,⟨Z2119,Z7634,Z2119,Z2119⟩,Z3434⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R Z6948 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2367,Z3774⟩,⟨⟨(R Z562 u76 76),Z6042,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,(R Z7188 u88 88),Z1478,Z1478⟩,(R u120 (R u116 Z2679 116) 120),Z4482⟩,⟨⟨(R u79 Z788 79),(R Z6350 u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1812,(R (R Z7388 u44 44) u108 108),Z1812,Z1812⟩,Z3071,Z4877⟩⟩,⟨⟨⟨Z162,(R Z5328 u90 90),Z162,Z162⟩,⟨Z1077,Z6763,Z1077,Z1077⟩,⟨Z2168,(R Z7672 u104 104),Z2168,Z2168⟩,Z3496⟩,⟨⟨Z372,(R (R Z5606 u32 32) u96 96),Z372,Z372⟩,⟨Z1300,(R (R Z7004 u44 44) u108 108),Z1300,Z1300⟩,(R Z2400 u102 102),Z3878⟩,⟨⟨(R u79 Z658 79),Z6108,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1509,Z7218,Z1509,Z1509⟩,(R u120 (R u118 Z2783 118) 120),(R (R Z4552 u32 32) u96 96)⟩,⟨⟨Z888,Z6414,Z888,Z888⟩,⟨Z1871,(R (R Z7448 u44 44) u108 108),Z1871,Z1871⟩,(R u127 Z3162 127),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5144 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z6530,Z966,Z966⟩,⟨(R u38 Z1946 38),(R Z7521 u88 88),(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R Z3226 u128 128)⟩,⟨⟨(R u65 Z226 65),Z5381,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u118 Z1122 118),(R (R Z6843 u44 44) u108 108),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R Z2240 u108 108),(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3639⟩,⟨⟨(R u65 Z450 65),Z5769,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z7087 u88 88),Z1388,Z1388⟩,(R u49 Z2510 49),Z4206⟩,⟨⟨Z720,Z6184,Z720,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7277 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2965,Z4780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5223 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,Z6628,Z1004,Z1004⟩,⟨Z2037,Z7567,Z2037,Z2037⟩,Z3318⟩,⟨⟨Z276,(R (R Z5456 u32 32) u96 96),Z276,Z276⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z6912 u44 44) u108 108),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,Z2348,Z3735⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5982,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1429,(R (R Z7132 u44 44) u108 108),Z1429,Z1429⟩,(R u49 Z2549 49),(R (R (R Z4378 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z753 79),Z6252,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1753,(R Z7336 u104 104),Z1753,Z1753⟩,(R u63 Z3025 63),(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5266 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,Z6720,Z1048,Z1048⟩,⟨Z2134,Z7644,Z2134,Z2134⟩,Z3454⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R (R (R Z6954 u44 44) u88 88) u108 108),Z1287,Z1287⟩,Z2378,Z3848⟩,⟨⟨Z618,Z6054,Z618,Z618⟩,⟨Z1490,Z7193,Z1490,Z1490⟩,(R u120 (R u116 Z2692 116) 120),(R (R Z4522 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6366 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R Z7403 u88 88),Z1817,Z1817⟩,(R u116 Z3099 116),Z4897⟩⟩,⟨⟨⟨Z174,(R (R Z5341 u32 32) u96 96),Z174,Z174⟩,⟨Z1082,(R (R Z6788 u44 44) u108 108),Z1082,Z1082⟩,⟨Z2179,(R (R Z7692 u44 44) u108 108),Z2179,Z2179⟩,Z3517⟩,⟨⟨Z390,(R (R Z5662 u32 32) u96 96),Z390,Z390⟩,⟨Z1304,(R (R (R Z7017 u44 44) u104 104) u108 108),Z1304,Z1304⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z3930 u32 32) u96 96)⟩,⟨⟨Z690,Z6120,Z690,Z690⟩,⟨Z1519,Z7227,Z1519,Z1519⟩,(R u63 Z2826 63),(R (R (R Z4740 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z6446,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1918 u102 102),(R Z7489 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3166 127),(R (R Z4974 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5156,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R Z6542 u104 104),Z971,Z971⟩,⟨Z1989,(R Z7527 u88 88),Z1989,Z1989⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z237 65),(R Z5419 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1135,(R Z6865 u104 104),Z1135,Z1135⟩,⟨Z2316,(R (R (R Z7823 u44 44) u104 104) u108 108),Z2316,Z2316⟩,Z3671⟩,⟨⟨Z471,Z5779,Z471,Z471⟩,⟨Z1393,(R Z7100 u104 104),Z1393,Z1393⟩,(R u49 Z2518 49),Z4246⟩,⟨⟨(R u15 Z741 15),Z6192,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1659,(R Z7307 u88 88),Z1659,Z1659⟩,Z2989,(R (R Z4788 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5230 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1011 116),(R (R Z6654 u44 44) u108 108),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z2045 38),(R (R Z7583 u44 44) u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3375⟩,⟨⟨Z287,(R (R Z5460 u32 32) u96 96),Z287,Z287⟩,⟨Z1236,Z6934,Z1236,Z1236⟩,(R u38 Z2356 38),Z3758⟩,⟨⟨(R u15 Z518 15),Z5994,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z7158 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u49 Z2610 49),(R Z4394 u90 90)⟩,⟨⟨Z758,(R Z6294 u88 88),Z758,Z758⟩,⟨(R Z1762 u114 114),(R Z7346 u104 104),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u127 Z3050 127),(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5273,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,Z6730,Z1063,Z1063⟩,⟨Z2142,Z7648,Z2142,Z2142⟩,Z3460⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1292,Z6972,Z1292,Z1292⟩,Z2386,Z3861⟩,⟨⟨(R u15 Z631 15),Z6066,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1496,(R Z7203 u88 88),Z1496,Z1496⟩,(R u49 Z2719 49),(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1825,Z7412,Z1825,Z1825⟩,Z3124,(R (R (R Z4926 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5353,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1090,(R Z6798 u88 88),Z1090,Z1090⟩,⟨(R Z2183 u108 108),Z7711,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3538⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5710 u32 32) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1308,Z7040,Z1308,Z1308⟩,(R u127 (R u79 Z2447 79) 127),(R (R Z4006 u32 32) u96 96)⟩,⟨⟨Z702,Z6130,Z702,Z702⟩,⟨Z1534,Z7238,Z1534,Z1534⟩,(R u49 Z2921 49),Z4751⟩,⟨⟨Z925,Z6454,Z925,Z925⟩,⟨Z1923,(R Z7502 u88 88),Z1923,Z1923⟩,(R Z3198 u54 54),(R (R (R Z5010 u32 32) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5090,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,Z6490,Z948,Z948⟩,⟨(R u38 Z1931 38),(R Z7511 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3210⟩,⟨⟨Z194,(R (R Z5368 u32 32) u96 96),Z194,Z194⟩,⟨(R u118 Z1109 118),(R (R Z6813 u44 44) u108 108),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R Z2212 u44 44),(R (R Z7743 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3589⟩,⟨⟨(R u1 Z415 1),(R (R Z5730 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R Z7048 u44 44) u108 108),Z1369,Z1369⟩,Z2478,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩,⟨⟨Z711,(R (R Z6150 u44 44) u108 108),Z711,Z711⟩,⟨(R (R Z1549 u90 90) u96 96),Z7249,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u113 Z2947 113),Z4769⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5198,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z978,Z6566,Z978,Z978⟩,⟨(R Z2025 u104 104),(R Z7542 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u38 Z256 38),(R Z5430 u90 90),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1179 u88 88) u119 119),(R Z6903 u88 88),(R (R Z1179 u88 88) u119 119),(R (R Z1179 u88 88) u119 119)⟩,Z2329,Z3683⟩,⟨⟨Z483,(R (R Z5935 u44 44) u108 108),Z483,Z483⟩,⟨Z1402,(R Z7111 u104 104),Z1402,Z1402⟩,(R u113 Z2533 113),(R (R Z4270 u32 32) u96 96)⟩,⟨⟨(R u79 Z746 79),Z6210,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3003,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,(R (R Z6676 u44 44) u108 108),Z1025,Z1025⟩,⟨Z2112,(R Z7617 u104 104),Z2112,Z2112⟩,Z3417⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5510 u32 32) u90 90) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1273,(R (R Z6941 u44 44) u108 108),Z1273,Z1273⟩,(R u38 Z2363 38),Z3764⟩,⟨⟨(R u79 Z555 79),Z6030,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,Z7177,Z1464,Z1464⟩,(R u113 Z2635 113),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u15 Z765 15),(R (R Z6332 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1785,Z7373,Z1785,Z1785⟩,(R u127 Z3062 127),Z4864⟩⟩,⟨⟨⟨Z159,Z5317,Z159,Z159⟩,⟨Z1074,(R Z6750 u88 88),Z1074,Z1074⟩,⟨Z2154,Z7663,Z2154,Z2154⟩,Z3491⟩,⟨⟨Z365,Z5591,Z365,Z365⟩,⟨Z1297,(R Z6985 u104 104),Z1297,Z1297⟩,Z2397,Z3873⟩,⟨⟨(R u79 Z648 79),Z6098,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R (R (R Z7210 u44 44) u88 88) u108 108),Z1506,Z1506⟩,(R u113 Z2744 113),(R (R Z4546 u32 32) u96 96)⟩,⟨⟨Z885,Z6408,Z885,Z885⟩,⟨(R u116 Z1854 116),(R Z7437 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u127 Z3152 127),(R (R (R Z4941 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5127 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z6504,Z961,Z961⟩,⟨(R u38 Z1939 38),(R (R Z7515 u88 88) u104 104),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u118 Z3221 118)⟩,⟨⟨(R u1 Z213 1),Z5374,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1119,(R (R Z6824 u44 44) u108 108),Z1119,Z1119⟩,⟨(R Z2236 u108 108),(R (R Z7762 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3613⟩,⟨⟨(R u65 Z440 65),(R (R Z5742 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z7082 u88 88),Z1381,Z1381⟩,(R (R Z2504 u104 104) u128 128),Z4142⟩,⟨⟨Z717,Z6174,Z717,Z717⟩,⟨Z1553,Z7264,Z1553,Z1553⟩,(R u113 Z2956 113),Z4776⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5215,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z987,Z6598,Z987,Z987⟩,⟨(R u38 Z2032 38),(R Z7556 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u38 Z267 38),(R (R Z5443 u32 32) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1188,Z6908,Z1188,Z1188⟩,Z2344,Z3718⟩,⟨⟨Z503,Z5962,Z503,Z503⟩,⟨Z1409,(R Z7121 u104 104),Z1409,Z1409⟩,(R u113 Z2537 113),(R (R Z4326 u32 32) u96 96)⟩,⟨⟨(R u79 Z750 79),Z6230,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z7321,Z1712,Z1712⟩,(R (R Z3017 u90 90) u114 114),Z4836⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5262 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,Z6716,Z1038,Z1038⟩,⟨Z2121,(R Z7636 u104 104),Z2121,Z2121⟩,Z3437⟩,⟨⟨(R u15 Z309 15),(R Z5522 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R Z6949 u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u38 Z2368 38),Z3823⟩,⟨⟨Z579,(R Z6046 u88 88),Z579,Z579⟩,⟨Z1480,Z7190,Z1480,Z1480⟩,(R u120 (R u116 Z2680 116) 120),Z4498⟩,⟨⟨(R u79 Z793 79),(R Z6354 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1813,(R Z7399 u88 88),Z1813,Z1813⟩,(R (R Z3092 u44 44) u52 52),Z4879⟩⟩,⟨⟨⟨Z164,(R (R (R Z5329 u32 32) u90 90) u96 96),Z164,Z164⟩,⟨Z1078,Z6768,Z1078,Z1078⟩,⟨Z2169,(R (R Z7673 u44 44) u108 108),Z2169,Z2169⟩,Z3498⟩,⟨⟨Z375,(R (R Z5607 u32 32) u96 96),Z375,Z375⟩,⟨Z1301,(R Z7009 u104 104),Z1301,Z1301⟩,(R u63 (R u15 Z2411 15) 63),Z3879⟩,⟨⟨(R u79 Z660 79),Z6110,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R Z7220 u104 104),Z1510,Z1510⟩,(R u120 (R u118 Z2794 118) 120),(R Z4733 u76 76)⟩,⟨⟨Z889,Z6420,Z889,Z889⟩,⟨(R u38 Z1873 38),(R (R Z7463 u44 44) u108 108),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3163 127),(R (R Z4971 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5147 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,Z6532,Z967,Z967⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z7523 u88 88),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z227 65),Z5393,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1123 u88 88),(R Z6849 u104 104),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2241,(R Z7799 u104 104),Z2241,Z2241⟩,Z3641⟩,⟨⟨(R u65 Z452 65),Z5770,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R (R (R Z7090 u44 44) u88 88) u108 108),Z1389,Z1389⟩,(R u49 Z2511 49),(R (R Z4210 u32 32) u96 96)⟩,⟨⟨Z721,Z6186,Z721,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7283 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2977,Z4782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1005 116),(R Z6630 u104 104),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2039,(R Z7571 u104 104),Z2039,Z2039⟩,Z3325⟩,⟨⟨Z281,(R (R Z5457 u32 32) u96 96),Z281,Z281⟩,⟨(R Z1205 u56 56),Z6920,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u38 Z2350 38),Z3738⟩,⟨⟨(R Z510 u90 90),Z5988,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z7144,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u49 Z2550 49),(R (R (R Z4380 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z754 79),(R (R Z6274 u44 44) u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z7338 u44 44) u108 108),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R u63 Z3037 63),(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5267 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1051,Z6721,Z1051,Z1051⟩,⟨Z2135,(R Z7645 u104 104),Z2135,Z2135⟩,Z3455⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1289,(R Z6955 u88 88),Z1289,Z1289⟩,Z2380,Z3854⟩,⟨⟨(R u15 Z620 15),Z6058,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1491,Z7194,Z1491,Z1491⟩,(R u116 Z2693 116),(R (R Z4524 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6374 u88 88) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,(R (R Z7404 u88 88) u104 104),Z1818,Z1818⟩,(R u116 Z3106 116),Z4900⟩⟩,⟨⟨⟨Z179,Z5342,Z179,Z179⟩,⟨Z1084,(R Z6793 u88 88),Z1084,Z1084⟩,⟨Z2180,(R (R Z7700 u44 44) u108 108),Z2180,Z2180⟩,Z3519⟩,⟨⟨(R Z400 u88 88),Z5671,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1305,(R Z7018 u104 104),Z1305,Z1305⟩,(R u127 (R u79 Z2437 79) 127),(R Z3974 u76 76)⟩,⟨⟨Z693,Z6122,Z693,Z693⟩,⟨Z1520,(R Z7231 u104 104),Z1520,Z1520⟩,Z2912,(R Z4741 u76 76)⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z6448,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1919 u102 102),(R Z7490 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3175,(R (R (R Z4980 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5177,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z6546,Z972,Z972⟩,⟨Z1999,(R Z7530 u88 88),Z1999,Z1999⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1153,(R (R Z6874 u44 44) u108 108),Z1153,Z1153⟩,⟨Z2318,(R (R (R Z7826 u44 44) u104 104) u108 108),Z2318,Z2318⟩,Z3672⟩,⟨⟨Z472,Z5785,Z472,Z472⟩,⟨Z1394,(R (R Z7102 u44 44) u108 108),Z1394,Z1394⟩,(R u49 Z2524 49),Z4250⟩,⟨⟨(R u79 Z742 79),Z6194,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7308 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2990,Z4789⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5231 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1012 116),(R (R Z6656 u44 44) u108 108),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2048,Z7587,Z2048,Z2048⟩,Z3392⟩,⟨⟨Z290,(R (R Z5462 u32 32) u96 96),Z290,Z290⟩,⟨Z1247,Z6935,Z1247,Z1247⟩,Z2358,Z3759⟩,⟨⟨(R u15 Z519 15),(R Z6002 u104 104),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z7163 u44 44) u108 108),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u116 (R u113 Z2622 113) 116),(R Z4395 u90 90)⟩,⟨⟨(R u15 Z759 15),Z6298,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1763 u102 102) u114 114),Z7352,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u127 Z3051 127),(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5288,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,Z6731,Z1064,Z1064⟩,⟨Z2144,Z7651,Z2144,Z2144⟩,Z3462⟩,⟨⟨(R u79 Z343 79),(R Z5547 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1293,Z6974,Z1293,Z1293⟩,Z2387,Z3862⟩,⟨⟨(R u15 Z634 15),Z6072,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,(R Z7204 u88 88),Z1497,Z1497⟩,(R u118 (R u113 Z2731 113) 118),(R (R Z4534 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6398 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1831,Z7423,Z1831,Z1831⟩,(R u63 Z3127 63),(R Z4930 u76 76)⟩⟩,⟨⟨⟨Z190,Z5356,Z190,Z190⟩,⟨Z1093,(R (R Z6799 u88 88) u104 104),Z1093,Z1093⟩,⟨(R Z2185 u108 108),(R (R (R Z7713 u44 44) u104 104) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3546⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5713 u32 32) u96 96),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,Z7041,Z1341,Z1341⟩,Z2454,(R (R Z4008 u32 32) u96 96)⟩,⟨⟨Z703,Z6132,Z703,Z703⟩,⟨Z1536,Z7240,Z1536,Z1536⟩,(R u49 Z2932 49),(R Z4754 u90 90)⟩,⟨⟨Z926,(R Z6466 u104 104),Z926,Z926⟩,⟨(R u38 Z1925 38),(R Z7504 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3200,(R (R Z5062 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5103 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z6492,Z951,Z951⟩,⟨(R u38 Z1933 38),(R Z7512 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u118 Z3211 118)⟩,⟨⟨(R u1 Z200 1),(R (R Z5369 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1110,Z6817,Z1110,Z1110⟩,⟨(R Z2214 u44 44),(R (R (R Z7749 u44 44) u104 104) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3595⟩,⟨⟨(R u1 Z426 1),(R (R Z5731 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,Z7052,Z1371,Z1371⟩,(R Z2479 u44 44),Z4122⟩,⟨⟨Z714,(R (R Z6152 u44 44) u108 108),Z714,Z714⟩,⟨(R Z1550 u96 96),(R Z7250 u104 104),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u113 Z2952 113),(R Z4770 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5208 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z981,Z6568,Z981,Z981⟩,⟨(R (R Z2027 u104 104) u119 119),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u38 Z260 38),Z5431,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R (R Z1180 u88 88) u119 119),Z6905,(R (R Z1180 u88 88) u119 119),(R (R Z1180 u88 88) u119 119)⟩,Z2330,Z3684⟩,⟨⟨Z484,Z5954,Z484,Z484⟩,⟨Z1403,Z7112,Z1403,Z1403⟩,(R u113 Z2534 113),(R (R Z4272 u32 32) u96 96)⟩,⟨⟨(R u79 Z747 79),(R (R Z6214 u44 44) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7316 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3013 u90 90) u114 114),(R (R (R Z4815 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5258 u32 32) u96 96),Z88,Z88⟩,⟨Z1031,(R (R Z6686 u44 44) u108 108),Z1031,Z1031⟩,⟨Z2113,(R (R Z7626 u44 44) u108 108),Z2113,Z2113⟩,Z3418⟩,⟨⟨(R Z298 u102 102),(R Z5514 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1277,(R Z6946 u88 88),Z1277,Z1277⟩,Z2364,Z3765⟩,⟨⟨(R u79 Z556 79),Z6032,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z7181 u104 104),Z1470,Z1470⟩,(R u113 Z2636 113),(R (R Z4470 u32 32) u96 96)⟩,⟨⟨(R u15 Z767 15),Z6334,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1788,(R (R (R Z7378 u44 44) u104 104) u108 108),Z1788,Z1788⟩,(R u127 Z3063 127),Z4866⟩⟩,⟨⟨⟨Z160,Z5320,Z160,Z160⟩,⟨Z1075,Z6751,Z1075,Z1075⟩,⟨Z2156,(R (R (R Z7668 u44 44) u104 104) u108 108),Z2156,Z2156⟩,Z3493⟩,⟨⟨Z366,(R (R Z5598 u32 32) u96 96),Z366,Z366⟩,⟨Z1298,(R (R Z6987 u44 44) u108 108),Z1298,Z1298⟩,(R Z2398 u102 102),Z3874⟩,⟨⟨(R u79 Z656 79),Z6100,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,Z7215,Z1507,Z1507⟩,(R u113 Z2745 113),(R (R Z4548 u32 32) u96 96)⟩,⟨⟨Z886,Z6410,Z886,Z886⟩,⟨(R u116 Z1860 116),(R (R Z7439 u44 44) u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u127 Z3153 127),(R Z4942 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5128,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R (R Z6514 u44 44) u108 108),Z964,Z964⟩,⟨(R u38 Z1942 38),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3222⟩,⟨⟨(R u65 Z221 65),Z5378,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1120 118),(R Z6832 u104 104),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R Z2237 u108 108),(R (R (R Z7777 u44 44) u104 104) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3620⟩,⟨⟨(R u65 Z441 65),(R (R Z5749 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z7084 u88 88),Z1382,Z1382⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z4146 u32 32) u96 96)⟩,⟨⟨Z718,(R Z6178 u88 88),Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7265 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2958 113),Z4778⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5218,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,(R (R Z6610 u44 44) u108 108),Z998,Z998⟩,⟨(R u38 Z2034 38),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u63 Z3270 63)⟩,⟨⟨Z268,Z5447,Z268,Z268⟩,⟨Z1194,Z6909,Z1194,Z1194⟩,Z2345,Z3719⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5978,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1410,(R (R Z7123 u44 44) u108 108),Z1410,Z1410⟩,(R u113 Z2538 113),(R (R Z4328 u32 32) u96 96)⟩,⟨⟨(R u79 Z751 79),Z6232,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1723 38),Z7332,(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z3018,(R (R Z4838 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5263 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1044,Z6718,Z1044,Z1044⟩,⟨Z2130,(R (R Z7638 u44 44) u108 108),Z2130,Z2130⟩,Z3451⟩,⟨⟨(R u15 Z320 15),(R Z5525 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z6951 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2375,Z3830⟩,⟨⟨(R Z588 u44 44),Z6050,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1481,Z7191,Z1481,Z1481⟩,(R u120 (R u116 Z2690 116) 120),(R (R Z4514 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6358 u88 88),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1814,(R Z7400 u88 88),Z1814,Z1814⟩,(R Z3094 u44 44),Z4890⟩⟩,⟨⟨⟨Z165,(R Z5335 u90 90),Z165,Z165⟩,⟨Z1079,(R (R Z6774 u44 44) u108 108),Z1079,Z1079⟩,⟨Z2171,Z7677,Z2171,Z2171⟩,Z3500⟩,⟨⟨Z377,(R (R Z5653 u32 32) u96 96),Z377,Z377⟩,⟨Z1302,(R (R Z7011 u44 44) u108 108),Z1302,Z1302⟩,(R u63 (R u15 Z2417 15) 63),Z3880⟩,⟨⟨Z671,(R Z6114 u88 88),Z671,Z671⟩,⟨Z1517,(R (R Z7222 u44 44) u108 108),Z1517,Z1517⟩,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R Z4735 u76 76)⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R (R Z6430 u44 44) u108 108),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1886,(R (R (R Z7469 u44 44) u104 104) u108 108),Z1886,Z1886⟩,(R u127 Z3164 127),(R (R Z4972 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5150,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z6534,Z969,Z969⟩,⟨(R (R u38 Z1950 38) u54 54),(R (R Z7524 u88 88) u104 104),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z232 65),Z5398,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z6851 u44 44) u108 108),Z1129,Z1129⟩,⟨Z2295,(R (R Z7808 u44 44) u108 108),Z2295,Z2295⟩,Z3642⟩,⟨⟨Z455,Z5772,Z455,Z455⟩,⟨Z1390,(R Z7094 u88 88),Z1390,Z1390⟩,(R u49 Z2513 49),(R (R Z4212 u32 32) u96 96)⟩,⟨⟨Z722,Z6188,Z722,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7286 u44 44) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2978,Z4783⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5225 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1006 116),(R (R (R Z6634 u44 44) u104 104) u108 108),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z2041 38),Z7577,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3352⟩,⟨⟨Z284,(R (R Z5458 u32 32) u96 96),Z284,Z284⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6925 u104 104),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2351,Z3739⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5990,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z7153 u44 44) u104 104) u108 108),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u49 Z2551 49),(R Z4382 u90 90)⟩,⟨⟨(R u79 Z755 79),(R (R Z6276 u44 44) u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1760 u102 102),Z7342,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u127 Z3045 127),(R (R Z4853 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5269,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1052,(R (R Z6726 u44 44) u108 108),Z1052,Z1052⟩,⟨Z2136,Z7646,Z2136,Z2136⟩,Z3456⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1290,(R Z6958 u88 88),Z1290,Z1290⟩,Z2381,Z3858⟩,⟨⟨(R u15 Z621 15),Z6060,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,(R Z7195 u104 104),Z1494,Z1494⟩,(R u116 (R Z2697 u114 114) 116),(R (R Z4528 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6378 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1819,(R (R (R Z7406 u44 44) u88 88) u108 108),Z1819,Z1819⟩,(R u116 Z3112 116),(R Z4921 u76 76)⟩⟩,⟨⟨⟨Z186,Z5345,Z186,Z186⟩,⟨Z1087,(R Z6794 u88 88),Z1087,Z1087⟩,⟨Z2181,Z7704,Z2181,Z2181⟩,Z3528⟩,⟨⟨(R Z401 u104 104),Z5688,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1306,(R (R Z7027 u44 44) u108 108),Z1306,Z1306⟩,(R u127 (R u79 Z2443 79) 127),Z3982⟩,⟨⟨Z694,Z6126,Z694,Z694⟩,⟨Z1525,(R (R Z7233 u44 44) u108 108),Z1525,Z1525⟩,(R u49 Z2917 49),(R Z4744 u76 76)⟩,⟨⟨Z917,Z6450,Z917,Z917⟩,⟨(R Z1920 u102 102),(R (R Z7494 u88 88) u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3177,(R (R (R Z5002 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z6548,Z973,Z973⟩,⟨Z2001,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2001,Z2001⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z239 65),(R Z5424 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R (R Z6877 u44 44) u108 108),Z1167,Z1167⟩,⟨Z2319,(R (R Z7833 u44 44) u108 108),Z2319,Z2319⟩,Z3675⟩,⟨⟨Z475,Z5824,Z475,Z475⟩,⟨Z1396,Z7106,Z1396,Z1396⟩,(R u113 Z2530 113),(R Z4258 u90 90)⟩,⟨⟨(R u79 Z743 79),Z6198,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7309 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2991,Z4791⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5236 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1016 116),Z6670,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2084,(R (R Z7592 u44 44) u108 108),Z2084,Z2084⟩,Z3395⟩,⟨⟨Z294,(R (R Z5463 u32 32) u96 96),Z294,Z294⟩,⟨Z1248,Z6936,Z1248,Z1248⟩,(R u38 Z2359 38),Z3760⟩,⟨⟨(R u15 Z531 15),Z6006,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z7166 u44 44) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u116 (R u113 Z2623 113) 116),(R Z4406 u90 90)⟩,⟨⟨(R u15 Z760 15),Z6310,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z7355 u104 104),Z1765,Z1765⟩,(R u127 Z3056 127),(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5299,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1070,Z6735,Z1070,Z1070⟩,⟨Z2145,(R Z7653 u104 104),Z2145,Z2145⟩,Z3465⟩,⟨⟨(R u79 Z344 79),(R Z5562 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1294,(R Z6975 u104 104),Z1294,Z1294⟩,Z2390,Z3863⟩,⟨⟨(R u79 Z645 79),Z6078,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R Z7205 u88 88),Z1499,Z1499⟩,(R u118 (R u113 Z2732 113) 118),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6402,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7427 u104 104),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u63 Z3128 63),(R Z4933 u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5363 u32 32) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1098 u54 54),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2186 u108 108),(R Z7717 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3547⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5715 u32 32) u96 96),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,Z7042,Z1343,Z1343⟩,(R Z2475 u44 44),(R Z4054 u76 76)⟩,⟨⟨Z705,Z6134,Z705,Z705⟩,⟨Z1546,(R Z7241 u104 104),Z1546,Z1546⟩,(R u113 Z2940 113),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨Z934,Z6470,Z934,Z934⟩,⟨(R u38 Z1926 38),(R (R Z7505 u88 88) u104 104),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R Z3201 u54 54),(R (R Z5077 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19976 ok19976)
