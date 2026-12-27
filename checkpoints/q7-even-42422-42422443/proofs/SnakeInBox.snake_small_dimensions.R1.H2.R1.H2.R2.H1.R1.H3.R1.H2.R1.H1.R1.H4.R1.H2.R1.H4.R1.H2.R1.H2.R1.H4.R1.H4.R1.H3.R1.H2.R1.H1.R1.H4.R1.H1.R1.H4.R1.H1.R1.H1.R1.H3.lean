import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s35331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457297) (lf 9002920916466635718676) (lf 90117)) (node (lf 778263) (lf 702640712344371216) (lf 111057922818122) (lf 778263)) (node (lf 68723570860077) (lf 8043744286519220420662) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 1004423676739420234) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907717) (lf 3359055) (lf 90167201890340) (lf 9731907717)) (node (lf 860197) (lf 702645110390882328) (lf 860197) (lf 860197)) (node (lf 1053962173196812426) (lf 1117015860944044116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 738665112927502344) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 3539325) (lf 882803388063383602) (lf 1812111379)) (node (lf 925713) (lf 8264916049926136627228) (lf 925713) (lf 925713)) (node (lf 51132995624981) (lf 1044912086343999500) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980596) (lf 666609714691473420) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462613) (lf 107214866645050) (lf 9003056044246666379320) (lf 101715094462613)) (node (lf 101717107859607) (lf 1080958476085624876) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 1004410480989077554) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 1098955282677628940) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597579) (lf 3522847) (lf 747687702123823140) (lf 1597579)) (node (lf 4362346525) (lf 9297933711458680799248) (lf 1099005860212703312) (lf 4362346525)) (node (lf 516151) (lf 9298239979323086733370) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 1044950569250971730) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3490135) (lf 8560118003799113007142) (lf 13624270987)) (node (lf 129205167038635) (lf 810731501447970840) (lf 129205167038635) (lf 129205167038635)) (node (lf 6241787917) (lf 9298239996915272777818) (lf 6241787917) (lf 6241787917)) (node (lf 111225898279995991999184976) (lf 801715504489578504) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 29139004497941) (lf 1008913528579162128) (lf 7748524321546269409330) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 9297996768450533867548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 81370236452884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 738667311950757900) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 138551552344128) (lf 1098989367538040892) (lf 6107144219)) (node (lf 35737953558553) (lf 9150593961442522431532) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 1004418177973239864) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 738671709997269012) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 9002812838871671652388) (lf 11074084997)) (node (lf 352291) (lf 9150422809263519252496) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 1117010363385823296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 6051162634893771505672) (lf 16175145191) (lf 16175145191))) (node (node (lf 702640716170477700) (lf 3195235) (lf 909818391442309158) (lf 702640716170477700)) (node (lf 3020201997) (lf 83568521379864) (lf 3020201997) (lf 3020201997)) (node (lf 1071978770998051014) (lf 122604673794056) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 74772159889416) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 1135014318682636312) (lf 1098976173398786098) (lf 99516339626117)) (node (lf 64325524332597) (lf 8265105201110486532124) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 1004413778584485924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 9002812825677532119052) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537319477269) (lf 138551552344148) (lf 891820485607211076) (lf 33537319477269)) (node (lf 136901614297269) (lf 1008905279020466228) (lf 136901614297269) (lf 136901614297269)) (node (lf 876647) (lf 7248535612) (lf 876647) (lf 876647)) (node (lf 1153058960071049438) (lf 7453286327881157722132) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 7453367401470543560740) (lf 11208302727)) (node (lf 1368103) (lf 963849490866536464) (lf 1368103) (lf 1368103)) (node (lf 1908935) (lf 9150548944137946316878) (lf 1908935) (lf 1908935)) (node (lf 15772246187) (lf 666607515668217864) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3277173) (lf 93465736609834) (lf 13892706439)) (node (lf 11476983951) (lf 8043744270026546003992) (lf 11476983951) (lf 11476983951)) (node (lf 63228026216531) (lf 1004384090159480844) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389300) (lf 909801898767892488) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642899) (lf 1135001672419401772) (lf 909828285167910968) (lf 14429642899)) (node (lf 134702591025301) (lf 819749694476828716) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057755) (lf 1004411579695415334) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 7453367388276404027404) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682637) (lf 1117024662070427760) (lf 9002956971651933814852) (lf 121506840682637)) (node (lf 94905178124557991190806554) (lf 8855419039062914973748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925315) (lf 107759388057668) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 990873288056471572) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 81371108868116) (lf 548875)) (node (lf 1319055) (lf 9150287701274697891856) (lf 990902975944425546) (lf 1319055)) (node (lf 68723839311925) (lf 9298276005921082507318) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547813) (lf 122609103372362) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3178833) (lf 8560280132286187012132) (lf 1138699)) (node (lf 466953) (lf 9150287705672744402968) (lf 466953) (lf 466953)) (node (lf 7315529803) (lf 8265123247394833252438) (lf 7315529803) (lf 7315529803)) (node (lf 1958123) (lf 747672308961034248) (lf 1958123) (lf 1958123))) (node (node (lf 10134659219) (lf 3441023) (lf 97863783120946) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 6862999529118679597084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045637) (lf 1099000914021089292) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 8117234002149041668108) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954912905) (lf 1135014320964337722) (lf 107757508788284) (lf 88520954912905)) (node (lf 135801968320663) (lf 8855364991469339918380) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766813) (lf 1004418177570586674) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 990868891083964428) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3309861) (lf 8560036937906308562980) (lf 1089541)) (node (lf 6509830169) (lf 810727103401459728) (lf 9003002015344788996178) (lf 6509830169)) (node (lf 1597507) (lf 1008919572671742016) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1099000918718709842) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3440987) (lf 1044926379994873894) (lf 1155085)) (node (lf 1417261) (lf 6863008534118911098904) (lf 1417261) (lf 1417261)) (node (lf 7315431437) (lf 122606687084582) (lf 7315431437) (lf 7315431437)) (node (lf 17181843694) (lf 7748434226463977652232) (lf 17181843694) (lf 17181843694))) (node (node (lf 83417800140907063963435012) (lf 1135014318145765392) (lf 909824988512075826) (lf 83417800140907063963435012)) (node (lf 33538930286643) (lf 1080949679992602652) (lf 33538930286643) (lf 33538930286643)) (node (lf 2040023) (lf 1044916484390510612) (lf 2040023) (lf 2040023)) (node (lf 66528306077753) (lf 747674511205515276) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361555) (lf 981897981551394894) (lf 7248412732) (lf 10537361555)) (node (lf 66524279136281) (lf 9298276000423524368428) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 1099000916973879352) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 747678907372978196) (lf 974943) (lf 974943)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 828752496758816804) (lf 13221601413)) (node (lf 1400995) (lf 963849490866372624) (lf 1400995) (lf 1400995)) (node (lf 12027736550504854511682) (lf 1080987063388209216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 630578718649188360) (lf 16712081641) (lf 16712081641))) (node (node (lf 774704907479523460) (lf 3178857) (lf 9002956955159259398182) (lf 774704907479523460)) (node (lf 7315234829) (lf 1080947480969347096) (lf 7315234829) (lf 7315234829)) (node (lf 6510223439) (lf 1004413776705437704) (lf 6510223439) (lf 6510223439)) (node (lf 16846315699) (lf 74774038937608) (lf 16846315699) (lf 16846315699))) (node (node (lf 810731505810817156) (lf 927848736091652124) (lf 945857082320977976) (lf 810731505810817156)) (node (lf 33538661720085) (lf 8265123215508996046876) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139083) (lf 1004423674189283364) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238713) (lf 828739302619283468) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569869) (lf 1008923977362178134) (lf 8117477227315245695044) (lf 51131384569869)) (node (lf 136351858475188) (lf 927840484922605620) (lf 136351858475188) (lf 136351858475188)) (node (lf 942187) (lf 1004411581708681284) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 9002812830075578630164) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 8560172045895129923620) (lf 11208417415)) (node (lf 1035927981061849222) (lf 8043744265628499492880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15637979273) (lf 9150593980134220103758) (lf 15637979273) (lf 15637979273)) (node (lf 8389533805) (lf 8559955857719852957704) (lf 8389533805) (lf 8389533805))) (node (node (lf 44531361882121) (lf 3375481) (lf 7748515309948968140842) (lf 44531361882121)) (node (lf 11409866894) (lf 9298122867041077215256) (lf 11409866894) (lf 11409866894)) (node (lf 102158438020455122562727954) (lf 1004400582834143244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187076642734132) (lf 1044909887320621064) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7896026202252887867526) (lf 1135014320561684532) (lf 9002920936257845018680) (lf 7896026202252887867526)) (node (lf 1098979476296319124) (lf 9150404810258172526636) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 1004423674323501094) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 8560172032700990390284) (lf 16846315707) (lf 16846315707))) (node (node (lf 990879889489084556) (lf 6346364587667236257808) (lf 1044942872938086468) (lf 990879889489084556)) (node (lf 102816283967642) (lf 9150666023434607001652) (lf 102816283967642) (lf 102816283967642)) (node (lf 8929278100447367282850) (lf 1004413780866187334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 9002956945263654748180) (lf 1204357)) (node (lf 1826971) (lf 6862963493724590800912) (lf 990907372917112912) (lf 1826971)) (node (lf 68723570810925) (lf 1008908577555349562) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449944167) (lf 120952655151184) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3162451) (lf 1098968476817391652) (lf 5033287691)) (node (lf 1400875) (lf 774702703086764056) (lf 1400875) (lf 1400875)) (node (lf 5033730061) (lf 8855446079352376918102) (lf 5033730061) (lf 5033730061)) (node (lf 1974385) (lf 7748380183268449107976) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 882803388868755506) (lf 12013723795)) (node (lf 133602945179827) (lf 9150395794262824747036) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 828743701672427540) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 6272631652368769122316) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876937) (lf 13086916672) (lf 107759387836476) (lf 10268876937)) (node (lf 1107986675685179542) (lf 1135001672419541036) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1135030266232520860) (lf 1099000916571226162) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 140754468946164) (lf 6567779561946705330196) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 765702101975515172) (lf 1409392645)) (node (lf 10805813401) (lf 819734301314039824) (lf 1044956067077619804) (lf 10805813401)) (node (lf 680003) (lf 117653516222528) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 122610311331932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 3375457) (lf 882796791798988838) (lf 86321394720907)) (node (lf 7315234859) (lf 8855256894083166552088) (lf 7315234859) (lf 7315234859)) (node (lf 44535523139655) (lf 666607518017028104) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986913395) (lf 9002812823478508863496) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840616371454885892) (lf 107212584779800) (lf 1044932977064804402) (lf 83418980840616371454885892)) (node (lf 33538661834789) (lf 8265069172313467502620) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843353) (lf 1004393987374891044) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259417144) (lf 8560054939110678544396) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550627475) (lf 1135020368882270286) (lf 1098999263142838332) (lf 12550627475)) (node (lf 3825639449) (lf 9150404814656219037748) (lf 3825639449) (lf 3825639449)) (node (lf 12987084341976450695200) (lf 122608834625596) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 7231889370199221420052) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7231862348606289805445) (lf 3178813) (lf 9002839860469435924516) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 1116971880478670864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430101703) (lf 1135039055815114816) (lf 14430101703) (lf 14430101703)) (node (lf 8255283307) (lf 8117197971152999383048) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301723143) (lf 3309933) (lf 1098969576329019430) (lf 5301723143)) (node (lf 59927477723149) (lf 8265069170114444247064) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750412305) (lf 1004423672310235144) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867123) (lf 7748515291257270468616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691192343) (lf 1080971123422527516) (lf 1098979471933276216) (lf 3691192343)) (node (lf 101716973740197) (lf 9298167905236374257692) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 1098968476817285156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018041) (lf 882782497342455820) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280076) (lf 1008926176385433690) (lf 945863679390908484) (lf 85837127663781805736280076)) (node (lf 136351858458776) (lf 963869282075836468) (lf 136351858458776) (lf 136351858458776)) (node (lf 1990885) (lf 107758515519556) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 7748461254658811691028) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3162439) (lf 891802893421166628) (lf 1122313)) (node (lf 466983) (lf 8855446040869469945872) (lf 466983) (lf 466983)) (node (lf 6107553867) (lf 1008923970718318676) (lf 6107553867) (lf 6107553867)) (node (lf 110016824881924623630630956) (lf 6567779555349635563528) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 79724190736521) (lf 3539321) (lf 909820590465564714) (lf 79724190736521)) (node (lf 130853293572238) (lf 9150593950447406153752) (lf 130853293572238) (lf 130853293572238)) (node (lf 133605092909203) (lf 1004410478438940684) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 8560235080896750436360) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18143619751945) (lf 963877534855512118) (lf 101162318168120) (lf 18143619751945)) (node (lf 1499191) (lf 8855274919476792344620) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 1004411579963850794) (lf 6510321749) (lf 6510321749)) (node (lf 9298289549712696230074) (lf 7748542315054057996300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 684626313834856464) (lf 7748542346939895201862) (lf 270359)) (node (lf 1126002723126591642) (lf 100061195796534) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258181) (lf 1004423676470984774) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 8560172037099036901396) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1044916484659019796) (lf 1204359)) (node (lf 999887088542466190) (lf 7895981161854204739600) (lf 1044956066809086032) (lf 999887088542466190)) (node (lf 95509714816837451367415836) (lf 1008908577555513402) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7449927751) (lf 14966161488) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403029131) (lf 3342675) (lf 801732000385220646) (lf 10403029131)) (node (lf 12550774955) (lf 9150359763266782461976) (lf 12550774955) (lf 12550774955)) (node (lf 6241787973) (lf 9298276023513268551766) (lf 6241787973) (lf 6241787973)) (node (lf 62129722695761) (lf 9002758780282980319240) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 882803390747803698) (lf 14161436819)) (node (lf 133603213631667) (lf 837755296893321244) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650899) (lf 1004410478975811604) (lf 16577650899) (lf 16577650899)) (node (lf 16577880279) (lf 7453223273088327909388) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416393353) (lf 123158389325888) (lf 945866977925742652) (lf 12416393353)) (node (lf 3825655861) (lf 8265123224305089069100) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1004411580903374904) (lf 1826911) (lf 1826911)) (node (lf 140754468896988) (lf 738671708118220820) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 4630683653) (lf 3277107) (lf 801730897652367396) (lf 4630683653)) (node (lf 15100813465) (lf 837748699823554576) (lf 15100813465) (lf 15100813465)) (node (lf 1728707) (lf 138546787287104) (lf 1728707) (lf 1728707)) (node (lf 8121032807) (lf 1099005860212703327) (lf 8121032807) (lf 8121032807))) (node (node (lf 95117487743109) (lf 3490145) (lf 9002893904764476096550) (lf 95117487743109)) (node (lf 33538124898317) (lf 8043618169236979400728) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 1004393985495842824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 8117396129536604045320) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626131) (lf 963877532842246168) (lf 990889781804892210) (lf 99516339626131)) (node (lf 64324987412517) (lf 1080949679992766492) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 882795693293994020) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 7305712370893166362636) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 123156241842260) (lf 7453376426261984362564) (lf 14698373275)) (node (lf 8120705081) (lf 9150422829054728552500) (lf 8120705081) (lf 8120705081)) (node (lf 15101304993) (lf 122609640030268) (lf 15101304993) (lf 15101304993)) (node (lf 2056415) (lf 765693307761541140) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 990882084149493796) (lf 4764803079)) (node (lf 1026919682631049378) (lf 8043708236831480463376) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023109831) (lf 1008919572671791182) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 6051198663690790535176) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3457393) (lf 828755797172748330) (lf 13892722831)) (node (lf 95119165653132) (lf 1008889885857841176) (lf 95119165653132) (lf 95119165653132)) (node (lf 7583965201) (lf 1098953083654234120) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 9002893888271801679880) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893319) (lf 107213927120940) (lf 8117450199120411656248) (lf 10268893319)) (node (lf 134702322573477) (lf 810742496564248620) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956382669815962) (lf 1004403883113906214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 990868890009960460) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 1080987066810892384) (lf 1098986069003206724) (lf 121506572230805)) (node (lf 67624059232307) (lf 1135006070466052148) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990887) (lf 990899676537126980) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 9002839851673342902292) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 84122371432583) (lf 3293511) (lf 909817291930681380) (lf 84122371432583)) (node (lf 7046897703) (lf 9298239956233342550032) (lf 7046897703) (lf 7046897703)) (node (lf 120410416439435) (lf 1008926169741606996) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 7453223270889304653832) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724123619464) (lf 3391869) (lf 1044928579286925354) (lf 79724123619464)) (node (lf 7583834157) (lf 6641602571436743295004) (lf 7583834157) (lf 7583834157)) (node (lf 1089990970752647314) (lf 122604942393356) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 9003001974662858768392) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330428896601853558792) (lf 1116999922186387510) (lf 8560280143281303289912) (lf 10330428896601853558792)) (node (lf 93696104730989123407757334) (lf 94563637657644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 97860763222066) (lf 6510321693) (lf 6510321693)) (node (lf 70926889558125) (lf 945832893065330700) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221199) (lf 6346382602065745772560) (lf 1044943972449714246) (lf 221199)) (node (lf 68723839311931) (lf 1135007169977516086) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 111057050402890) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 7748542319452104507412) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 945837291111841812) (lf 155653)) (node (lf 86441664369572614215221262) (lf 7895909104260166680592) (lf 1098989367538090058) (lf 86441664369572614215221262)) (node (lf 68723570860061) (lf 8265105215404137693238) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1044946171204460618) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 3457359) (lf 1098968476817162276) (lf 10268778629)) (node (lf 3825508361) (lf 7895909108658213191704) (lf 3825508361) (lf 3825508361)) (node (lf 8634058124478159274122) (lf 1135030259721961556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 9002749773083725561864) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3359103) (lf 891810587452342322) (lf 3422724115)) (node (lf 7583834129) (lf 8855211860285916020764) (lf 7583834129) (lf 7583834129)) (node (lf 64327135158341) (lf 1044957718492545036) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748852) (lf 7231790286609372577804) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10268893333) (lf 1008913531397734458) (lf 1098979471933669432) (lf 10268893333)) (node (lf 135802102669479) (lf 1116987273641459756) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 1004411580500721714) (lf 8389369885) (lf 8389369885)) (node (lf 68726792364093) (lf 8560235083095773691916) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335443) (lf 3178789) (lf 7231871364596804927524) (lf 1335443)) (node (lf 6509830173) (lf 6715425569931664982032) (lf 134148204101712) (lf 6509830173)) (node (lf 4362575929) (lf 9298276008120105762874) (lf 4362575929) (lf 4362575929)) (node (lf 15638257863) (lf 1044957723190165586) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3539287) (lf 828753598149492774) (lf 11476885643)) (node (lf 12550758539) (lf 8264952076524132401176) (lf 12550758539) (lf 12550758539)) (node (lf 7315529741) (lf 9150666047623862812768) (lf 7315529741) (lf 7315529741)) (node (lf 140753663541480) (lf 7231925392399170682888) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46731190542357) (lf 1080953530431176720) (lf 8117459203021131530290) (lf 46731190542357)) (node (lf 8929061900174174208146) (lf 927827290380304412) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843415) (lf 122605479264276) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 7231871351402665394188) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 113255335444515) (lf 115454224498748) (lf 3959644179)) (node (lf 66524816023607) (lf 9298167914032467279916) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 1004423675531460664) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 9002749779680795328532) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 828752495416639524) (lf 13221568645)) (node (lf 417827) (lf 9297996761853464100880) (lf 417827) (lf 417827)) (node (lf 15369543813) (lf 1135024762163740736) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 6124949611188743929864) (lf 16712016103) (lf 16712016103))) (node (node (lf 774698310208405636) (lf 3260771) (lf 1044926379995037734) (lf 774698310208405636)) (node (lf 7315234853) (lf 963853888912883736) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998050958) (lf 882780300131205128) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 945830694041911304) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 878301993364799516) (lf 882806686598266936) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 8855401011470265925660) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 90166329475108) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018101) (lf 828739301277106188) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537050976269) (lf 981902377450422358) (lf 9002902928456405270596) (lf 33537050976269)) (node (lf 136901614297241) (lf 1080962874132135988) (lf 136901614297241) (lf 136901614297241)) (node (lf 942183) (lf 14966161468) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 801722102901522452) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 882795692287361060) (lf 13355786375)) (node (lf 12282290311) (lf 1008885487811330064) (lf 12282290311) (lf 12282290311)) (node (lf 1630345) (lf 9298122896727891165262) (lf 1630345) (lf 1630345)) (node (lf 1126030764498567338) (lf 7231790284410349322248) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1695887) (lf 3309941) (lf 7305793452179133595690) (lf 1695887)) (node (lf 16040419495) (lf 8265105198911463276568) (lf 16040419495) (lf 16040419495)) (node (lf 102158438020456222141603906) (lf 738667311078342668) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582258228) (lf 9002920909869565952008) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12282159239) (lf 107214463828020) (lf 8117477220718175928376) (lf 12282159239)) (node (lf 134702322458773) (lf 819749695819005996) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555816989) (lf 1004413778718703654) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 882782498147827724) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 1135039060579942512) (lf 8560280149878373056580) (lf 121506572181645)) (node (lf 102816351084699) (lf 8855446060660679245876) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 122608700719172) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 1044916484390223892) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 1098959680724140052) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 9297861653864642740240) (lf 9003002010946742485066) (lf 1826977)) (node (lf 35738221912093) (lf 927843783054721082) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369543845) (lf 1099000918181838922) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3211601) (lf 990882085223497764) (lf 2885787659)) (node (lf 860217) (lf 9297861658262689251352) (lf 860217) (lf 860217)) (node (lf 5436432397) (lf 8855419057754612645974) (lf 5436432397) (lf 5436432397)) (node (lf 16040911055) (lf 7231871349203642138632) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3506559) (lf 1098976173398392882) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 810733699129049116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995510293) (lf 1004392886789505044) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 8559955859918876213260) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715631349909) (lf 113262784528448) (lf 945863679390810172) (lf 101715631349909)) (node (lf 828762948696850582) (lf 1008900880974118956) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103322218653) (lf 97863783145522) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 1044912086612508684) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 747687705345048612) (lf 1409359877)) (node (lf 4362346513) (lf 8264952072126085890064) (lf 1044950569519480914) (lf 4362346513)) (node (lf 565315) (lf 1080977167783411776) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1044956066809110620) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946296333) (lf 3473755) (lf 91266713354278) (lf 1946296333)) (node (lf 3020251173) (lf 819738699360550936) (lf 3020251173) (lf 3020251173)) (node (lf 7315628045) (lf 122608834625599) (lf 7315628045) (lf 7315628045)) (node (lf 140753663541480) (lf 8117369107938839773192) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83418980732527781374738436) (lf 878287699444989976) (lf 9002920932959310135346) (lf 83418980732527781374738436)) (node (lf 31339638579237) (lf 1116978477548437532) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761433) (lf 81371108990996) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515496) (lf 765688906493804556) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361547) (lf 1008919579315667022) (lf 134148203872316) (lf 10537361547)) (node (lf 4362543157) (lf 819754092523339828) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 107756703440956) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 7748380189865518874644) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 7748461263454904713252) (lf 11074183301)) (node (lf 1466531) (lf 981863889644290064) (lf 1466531) (lf 1466531)) (node (lf 12027664488512300269574) (lf 1117015860944044096) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621465828) (lf 7231754255613330292744) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1171471) (lf 3178861) (lf 8560280133385698639910) (lf 1171471)) (node (lf 33538124849165) (lf 1116976278525181976) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965263) (lf 74773166686216) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 1098953083654209544) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733704834072708) (lf 107212853379100) (lf 990893079265771576) (lf 810733704834072708)) (node (lf 64325524299813) (lf 9298140883638609985564) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733373595) (lf 1044925280483532836) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114361) (lf 8117396131735627300876) (lf 16712114361) (lf 16712114361))) (node (node (lf 85835946946058649289785356) (lf 1080981571400237142) (lf 8560199085085080240196) (lf 85835946946058649289785356)) (node (lf 1116994424628740248) (lf 8265069185507607035956) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 106994141370981130044981282) (lf 909834881834975295) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 828743699323617300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 882795694166409252) (lf 13355901063)) (node (lf 319525) (lf 8265105194513416765456) (lf 319525) (lf 319525)) (node (lf 1908873) (lf 9298167932724164952142) (lf 1908873) (lf 1908873)) (node (lf 68727060930605) (lf 666607518889443336) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957261) (lf 3424633) (lf 8117450191423830261802) (lf 5435957261)) (node (lf 15973302438) (lf 8265123213309972791320) (lf 15973302438) (lf 15973302438)) (node (lf 102158438020456222074355730) (lf 1004403881369075724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 74774039101448) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253401) (lf 107214598045750) (lf 945857082321141816) (lf 1253401)) (node (lf 9002839869819446395028) (lf 9297978762848117375020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369947) (lf 122606687453222) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 882782500026875916) (lf 16846250203) (lf 16846250203))) (node (node (lf 990878240020267148) (lf 6641512492847125954576) (lf 9003056050843736145988) (lf 990878240020267148)) (node (lf 137451504287914) (lf 9298239976024551850036) (lf 137451504287914) (lf 137451504287914)) (node (lf 1876069) (lf 108858027147334) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 882786896194338836) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 8560280123490093989908) (lf 1335429)) (node (lf 1237135) (lf 774698305040252944) (lf 1044950569250865232) (lf 1237135)) (node (lf 68723570810909) (lf 1080966172667019322) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986815079) (lf 122610311200848) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885902347) (lf 3195219) (lf 7231889380094826070054) (lf 2885902347)) (node (lf 10994736881380184383522) (lf 774702704428941336) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7315628107) (lf 9150593984532266614870) (lf 7315628107) (lf 7315628107)) (node (lf 62129856946281) (lf 8117315064743311228936) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 810727101253836816) (lf 7748515314347014651954) (lf 14161207443)) (node (lf 102816485367955) (lf 9297969746852769595420) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104422856248672278) (lf 1004403881905946644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 6789140486433576091660) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416393365) (lf 117658683621440) (lf 1098986069003108412) (lf 12416393365)) (node (lf 1107986125593821334) (lf 8265105209906579554348) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1135030266232520860) (lf 101161445589048) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606975708) (lf 6789140490831622602772) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 8560054952304818077732) (lf 2483134469)) (node (lf 10805813393) (lf 7896026197850478526480) (lf 9003056064037875679324) (lf 10805813393)) (node (lf 1614019) (lf 123151745450048) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1099000919389798492) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3408225) (lf 7748515307749944885286) (lf 95117487743115)) (node (lf 33538124898341) (lf 9150404799263056248856) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806791) (lf 1004384089891045384) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255348851) (lf 828737102253850632) (lf 8255348851) (lf 8255348851))) (node (node (lf 83418980840616371656237060) (lf 927848735823216664) (lf 97863783284786) (lf 83418980840616371656237060)) (node (lf 33538661834773) (lf 8855364982673246896156) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711950489) (lf 1004400584444756004) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710125199416) (lf 765688909715030028) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698111123) (lf 117658683621460) (lf 127550597431356) (lf 14698111123)) (node (lf 8120639541) (lf 837768491032854580) (lf 8120639541) (lf 8120639541)) (node (lf 106390194929471084095471648) (lf 122609103093820) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 7453250299084138692628) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3277117) (lf 882795691481989156) (lf 1105927)) (node (lf 99517413499013) (lf 1134986279256588304) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843527) (lf 1135043453861691456) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 8559919828922833928200) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3211631) (lf 7231925411090868355114) (lf 9731956875)) (node (lf 95119232770189) (lf 8855364980474223640600) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 1044909887320743944) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306159701) (lf 8117450172732132589576) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838675991) (lf 1116999920441557020) (lf 7453367412465659838520) (lf 5838675991)) (node (lf 101716973740181) (lf 9298239962830412316700) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 1099000915631702052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712016057) (lf 909804095509331980) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127663780156267462668) (lf 1080983770423492698) (lf 990899676335702084) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 981883680853753908) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 122608700489796) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 8117396136133673811988) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1677795335) (lf 3211591) (lf 909817290051633188) (lf 1677795335)) (node (lf 319497) (lf 9150593946049359642640) (lf 319497) (lf 319497)) (node (lf 58829174300683) (lf 1080981565829988436) (lf 58829174300683) (lf 58829174300683)) (node (lf 1957999) (lf 6789140484234552836104) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3187075) (lf 990885382684540970) (lf 88520417976457)) (node (lf 532525) (lf 9298167903037351002136) (lf 532525) (lf 532525)) (node (lf 1089990970954113218) (lf 1004411577950584844) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028021) (lf 9002956938666584981512) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 31338296188949) (lf 981891933365026870) (lf 1098979471933440056) (lf 31338296188949)) (node (lf 30239992635415) (lf 9150422824656682041388) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057749) (lf 1004423674591936554) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 8117477196528920117260) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 8264825971336519286800) (lf 1044943972181082182) (lf 270351)) (node (lf 35738222026805) (lf 1008906378532094006) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 108858899685446) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 882786898073387028) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 9003056024455457079316) (lf 1597575)) (node (lf 1318945) (lf 8264916043329066860560) (lf 120953527566416) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 8043744288718243676218) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7986798663) (lf 134148203995216) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3359063) (lf 828753594928267302) (lf 11476770955)) (node (lf 11611234443) (lf 9297933715856727310360) (lf 11611234443) (lf 11611234443)) (node (lf 7315529797) (lf 8855446081551400173658) (lf 7315529797) (lf 7315529797)) (node (lf 7584194665) (lf 7231889363602151653384) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 107212048072720) (lf 9002893911361545863218) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 8264979100320919928860) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134423) (lf 1004411578487455764) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 738667310071709708) (lf 16577880247) (lf 16577880247))) (node (node (lf 6789122479188201341064) (lf 131952334995520) (lf 990902974870536252) (lf 6789122479188201341064)) (node (lf 31339772813337) (lf 8855419034664868462636) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 1004413779926663224) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 7748371182666264117268) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 801730898994544676) (lf 4630814725)) (node (lf 15100813457) (lf 837748701165731856) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 981902372551442496) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 1099005867393450088) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293082253) (lf 3514795) (lf 891803991053746214) (lf 95118293082253)) (node (lf 59927477723179) (lf 9150422813661565763608) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717255) (lf 1004400582565707784) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 981891931351760920) (lf 9003001997752602951730) (lf 86321931657349)) (node (lf 64324987412501) (lf 1116978477548601372) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 1004410480049553444) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130793) (lf 801717704855011340) (lf 16712130793) (lf 16712130793))) (node (node (lf 8043618171440365453450) (lf 123158389325908) (lf 891820483728162884) (lf 8043618171440365453450)) (node (lf 66524816023577) (lf 9297996781644673400884) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564941984) (lf 122610311200828) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 6789203541226405904404) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 1044925280483246116) (lf 4765048839)) (node (lf 1026915284114751620) (lf 8265069165716397735952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 1080977167783460942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 6124985639985762959368) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171595) (lf 3482023) (lf 882798990016872490) (lf 1171595)) (node (lf 11611226252) (lf 1080947480969510936) (lf 11611226252) (lf 11611226252)) (node (lf 12396716473473078771728) (lf 1098953083654496264) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 66528305913909) (lf 909801896888844296) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282175639) (lf 1080971124496269356) (lf 8560172056890246201400) (lf 12282175639)) (node (lf 134702322573461) (lf 8855247897879028072492) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 122606687060006) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1044912086343712780) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 1080987068958376032) (lf 8117513256112264724548) (lf 121506572230797)) (node (lf 67623924949035) (lf 8043744285419708792884) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 1044942872669577284) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 882786895388966932) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9731907719) (lf 3342663) (lf 945846087204864036) (lf 9731907719)) (node (lf 7046750217) (lf 6346382606463792283672) (lf 7046750217) (lf 7046750217)) (node (lf 1053962173398212802) (lf 1117012562409111636) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449927759) (lf 738665111048454152) (lf 7449927759) (lf 7449927759))) (node (node (lf 87970662170764) (lf 3416479) (lf 828760191998033970) (lf 87970662170764)) (node (lf 7583670289) (lf 6715389547731715719196) (lf 7583670289) (lf 7583670289)) (node (lf 8929206034056095482002) (lf 1004418175020449804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 1044909887589253128) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330428900450345598984) (lf 1135014320695902262) (lf 990893080339775544) (lf 10330428900450345598984)) (node (lf 101717107957927) (lf 963864884029161516) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 97862910705714) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558077) (lf 990868890010124300) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 516123) (lf 6641530507245635469328) (lf 945866977925791818) (lf 516123)) (node (lf 33539064504349) (lf 927841584434233398) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 122609103142986) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 8117477200926966628372) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 990873288056635412) (lf 286725)) (node (lf 1319067) (lf 8264843985735028801552) (lf 8117513259410799607882) (lf 1319067)) (node (lf 35738221977645) (lf 8855401025763917086774) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241445) (lf 1044957722653294666) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268844169) (lf 3490127) (lf 8117513238520078680100) (lf 10268844169)) (node (lf 7046897701) (lf 8264843990133075312664) (lf 7046897701) (lf 7046897701)) (node (lf 5436432453) (lf 1135039055815114836) (lf 5436432453) (lf 5436432453)) (node (lf 1974511) (lf 6272640657369000624136) (lf 1974511) (lf 1974511))) (node (node (lf 5570207763) (lf 3383707) (lf 97861904072754) (lf 5570207763)) (node (lf 1466419) (lf 9150359765465805717532) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 76973062479884) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 666609716033650700) (lf 2023543) (lf 2023543))) (node (node (lf 10268893321) (lf 1080971125435793466) (lf 891820483057057852) (lf 10268893321)) (node (lf 100617327796375) (lf 1135001672419377196) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 97862910869554) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 9002956940865608237068) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597587) (lf 3227941) (lf 747687703466000420) (lf 1597587)) (node (lf 2214797329) (lf 810727102059282448) (lf 8560280157574954451026) (lf 2214797329)) (node (lf 4362575905) (lf 113255335444544) (lf 4362575905) (lf 4362575905)) (node (lf 15638257831) (lf 115455969452114) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3359067) (lf 9002839861568947552294) (lf 13624369291)) (node (lf 15772115115) (lf 8855247886883911794712) (lf 15772115115) (lf 15772115115)) (node (lf 7315628101) (lf 9298240000213807661152) (lf 7315628101) (lf 7315628101)) (node (lf 140753663541480) (lf 7453286321284087955464) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46732801155093) (lf 1080971122617221136) (lf 891810590002561074) (lf 46732801155093)) (node (lf 8929061901273685835922) (lf 85767544635420) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950551) (lf 990873288258060308) (lf 16711950551) (lf 16711950551)) (node (lf 66528440393833) (lf 747674509326467084) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107127819) (lf 113262784577614) (lf 120952453726268) (lf 6107127819)) (node (lf 3825655833) (lf 9150666019036560490540) (lf 3825655833) (lf 3825655833)) (node (lf 1827035) (lf 101162318291000) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 6789149498030877360148) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000375941) (lf 3522871) (lf 7231952429390097743908) (lf 10000375941)) (node (lf 1351843) (lf 927820693310537744) (lf 1351843) (lf 1351843)) (node (lf 125357547602052) (lf 1008926169741606976) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145189) (lf 6567671468958578475016) (lf 16175145189) (lf 16175145189))) (node (node (lf 774704907479523466) (lf 3309923) (lf 91266713518118) (lf 774704907479523466)) (node (lf 4094009357) (lf 981868287690801176) (lf 4094009357) (lf 4094009357)) (node (lf 1071978770998018190) (lf 1004410478170505224) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 990866690986704904) (lf 16577880243) (lf 16577880243))) (node (node (lf 702645114753925252) (lf 878304192388087836) (lf 909828284765143096) (lf 702645114753925252)) (node (lf 64325255864357) (lf 9150548916650155622428) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139091) (lf 122606553006116) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283577) (lf 7231952416195958210572) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 909834882237677636) (lf 51129237020685)) (node (lf 136901614280857) (lf 1116991671687970868) (lf 136901614280857) (lf 136901614280857)) (node (lf 843843) (lf 134155384815676) (lf 843843) (lf 843843)) (node (lf 8658067577) (lf 8560090972305744085012) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 7748515306650433257508) (lf 11208351879)) (node (lf 15503646887) (lf 1080943082922999824) (lf 15503646887) (lf 15503646887)) (node (lf 1908933) (lf 8265123242996786741326) (lf 1908933) (lf 1908933)) (node (lf 7584194667) (lf 666607517010395144) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187857) (lf 3342709) (lf 7453367404769078444074) (lf 1187857)) (node (lf 16040419471) (lf 8855401009271242670104) (lf 16040419471) (lf 16040419471)) (node (lf 102157552558725185994768402) (lf 1004392886252634124) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434528969722038816768052) (lf 945830694042075144) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 107214463991860) (lf 8560199078488010473528) (lf 14429642887)) (node (lf 828761849185206420) (lf 8264961094718503436332) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241869909) (lf 122606687223846) (lf 6241869909) (lf 6241869909)) (node (lf 16980598971) (lf 7748515293456293724172) (lf 16980598971) (lf 16980598971))) (node (node (lf 720662262378037388) (lf 1135043458626453624) (lf 990899677409542212) (lf 720662262378037388)) (node (lf 138001260109995) (lf 9150593965840568942644) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 1098986069003329604) (lf 1990819) (lf 1990819)) (node (lf 1157563659344281824) (lf 81371108704276) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 8117513229723985657876) (lf 1106053)) (node (lf 1269911) (lf 6641602564839673528336) (lf 1044946171472969802) (lf 1269911)) (node (lf 68723839311917) (lf 102260219052090) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099005867796758692) (lf 115455096930384) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 5033271307) (lf 3244369) (lf 1044925280752042020) (lf 5033271307)) (node (lf 860169) (lf 6641602569237720039448) (lf 860169) (lf 860169)) (node (lf 6241738821) (lf 9150566962934502342742) (lf 6241738821) (lf 6241738821)) (node (lf 1958119) (lf 7453232278088559411208) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 3539327) (lf 7305793456577180106802) (lf 12013707411)) (node (lf 102816619602099) (lf 8264952078723155656732) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045589) (lf 1004393986301149204) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 666609717912698892) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 5637668899) (lf 990899676335603772) (lf 10805780629)) (node (lf 1107986675685277862) (lf 1080958476085788716) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138553499295962) (lf 97863783407666) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719069) (lf 9003056020057410568204) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 9002758795676143108132) (lf 2483101701)) (node (lf 6509830161) (lf 8855247882485865283600) (lf 9003056058540317540434) (lf 6509830161)) (node (lf 581699) (lf 1117005965339246656) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1044957723861254236) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020038157) (lf 3490139) (lf 1098969576328626214) (lf 3020038157)) (node (lf 4094009387) (lf 819738700702728216) (lf 4094009387) (lf 4094009387)) (node (lf 12249052440094292082700) (lf 630578720997998600) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 17181843688) (lf 8560090965708674318344) (lf 17181843688) (lf 17181843688))) (node (node (lf 83418980840616371656237074) (lf 878301993096364056) (lf 945853783786258482) (lf 83418980840616371656237074)) (node (lf 31339638579221) (lf 1134992876326354972) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711868569) (lf 122605479493652) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 7231889365801174908940) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550643867) (lf 1080977173353726030) (lf 1098993765584617532) (lf 12550643867)) (node (lf 35737953542169) (lf 819754093865517108) (lf 35737953542169) (lf 35737953542169)) (node (lf 12987084341976450695248) (lf 107758515421244) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105595) (lf 747678909252026388) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 8560118002699601379364) (lf 13221666949)) (node (lf 1351717) (lf 1008885487811166224) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1135030259721961536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 7453115184498247565320) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3244397) (lf 1044926380263669798) (lf 5301739535)) (node (lf 59927477723173) (lf 1134990677303099416) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465169) (lf 122604673957896) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 7453367386077380771848) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733705035423876) (lf 963877533110681628) (lf 1044936275599523896) (lf 810733705035423876)) (node (lf 64325524299797) (lf 8855446047466539712540) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 90167202013220) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 8560117989505461846028) (lf 17249018089) (lf 17249018089))) (node (node (lf 85837127537679366701088780) (lf 1117010368419266646) (lf 909834884116725828) (lf 85837127537679366701088780)) (node (lf 1116994424628740248) (lf 8855364995867386429492) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892581) (lf 909834883244310596) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 7231952420594004721684) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 9002893903664964468772) (lf 13356032135)) (node (lf 2617548809) (lf 8855401004873196158992) (lf 2617548809) (lf 2617548809)) (node (lf 127556637982856) (lf 9150666037728258162766) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584194605) (lf 9002677715489687502856) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957257) (lf 3449251) (lf 8560172049193664806954) (lf 5435957257)) (node (lf 15973302414) (lf 9298140881439586730008) (lf 15973302414) (lf 15973302414)) (node (lf 133605361377491) (lf 122604942229516) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 1098953083654373384) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13745439023113) (lf 927848737836482614) (lf 990893079265935416) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 837764092986343468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241869853) (lf 1099000915765919782) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 9002893890470824935436) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489035404) (lf 684626312492679184) (lf 1098986069003436100) (lf 990879889489035404)) (node (lf 137451504287898) (lf 9298276004821570879540) (lf 137451504287898) (lf 137451504287898)) (node (lf 7315726437) (lf 122608834707526) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 7748515297854340235284) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 990873289130475540) (lf 1597573)) (node (lf 1826967) (lf 7600833256674315042832) (lf 115455969345616) (lf 1826967)) (node (lf 68723570745373) (lf 1116994970222854202) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 127550328922192) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3277139) (lf 765703203366191142) (lf 5033517067)) (node (lf 10994736873683535806474) (lf 8264916047727113371672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6241738765) (lf 9298167937122211463254) (lf 6241738765) (lf 6241738765)) (node (lf 62129856946257) (lf 8560036922513145774088) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013756563) (lf 89619861864464) (lf 8117450195821876772914) (lf 12013756563)) (node (lf 133603213615283) (lf 819740898383806492) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248573974) (lf 122605479100436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 738667308729532428) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780617) (lf 117660831105088) (lf 909835981346619452) (lf 10805780617)) (node (lf 1515577) (lf 8855401020266358947884) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 122607895019576) (lf 138553297944732) (lf 138553297944732)) (node (lf 140754468946140) (lf 738671706776043540) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 765702103854563364) (lf 4630618117)) (node (lf 15100813469) (lf 8855256889685120040976) (lf 1098999263142969436) (lf 15100813469)) (node (lf 1630403) (lf 131948912214080) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 127550597431391) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049483) (lf 3440993) (lf 8560172046994641551398) (lf 95118293049483)) (node (lf 24741897609229) (lf 9297978751853001097240) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 738665112055087112) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679251) (lf 7231952413996934955016) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 107212584943640) (lf 1098976173398556722) (lf 86321931657363)) (node (lf 64325524299827) (lf 981870486714220572) (lf 64325524299827) (lf 64325524299827)) (node (lf 2039961) (lf 1004403882979688484) (lf 2039961) (lf 2039961)) (node (lf 136905775554793) (lf 801717703512834060) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627467) (lf 117660831105108) (lf 1099005860212703292) (lf 12550627467)) (node (lf 66524279119897) (lf 8264979113515059462196) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450596896) (lf 6375997500) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056439) (lf 765693305882492948) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1006706695) (lf 3326269) (lf 909817289648865316) (lf 1006706695)) (node (lf 125906229502117) (lf 927820693713305616) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165191) (lf 963883575726997582) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 630578721870413832) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3285391) (lf 801734199408476202) (lf 9731956871)) (node (lf 95119165653132) (lf 9150512885654113337368) (lf 95119165653132) (lf 95119165653132)) (node (lf 7584096337) (lf 74774039224328) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867109) (lf 8560172030501967134728) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 882806687403638840) (lf 5838921751)) (node (lf 134702591025331) (lf 9298275991627431346204) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 1004396186532397094) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 76971183144972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736230924) (lf 1117012567442522202) (lf 1044942872669454404) (lf 85837127663781805736230924)) (node (lf 33539064487979) (lf 1008905279020630068) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 8560117993903508357140) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1677860873) (lf 3227975) (lf 8117477209723059650596) (lf 1677860873)) (node (lf 860199) (lf 9298167898639304491024) (lf 860199) (lf 860199)) (node (lf 58829979607051) (lf 1117010363385823316) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584211051) (lf 738665109706276872) (lf 7584211051) (lf 7584211051))) (node (node (lf 720655664502898824) (lf 3219847) (lf 93465736773674) (lf 720655664502898824)) (node (lf 368657) (lf 9150666008041444212760) (lf 368657) (lf 368657)) (node (lf 981902380672499858) (lf 909804096918732812) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641205941) (lf 8560280116893024223240) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31337759285257) (lf 1008913531129298998) (lf 8560235107285029503032) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 9297996777246626889772) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555767837) (lf 1099000916034355242) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084845) (lf 909804097791148044) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 778273) (lf 8855121781696298680336) (lf 108858899562566) (lf 778273)) (node (lf 35738222026797) (lf 1080963973643763766) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 122608834936902) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 9002893894868871446548) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1098959680724369428) (lf 1204363)) (node (lf 2214830105) (lf 8855211853688846254096) (lf 1098999263142838352) (lf 2214830105)) (node (lf 532543) (lf 8265105217603160948794) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 134155384815696) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3408215) (lf 7231952430489609371686) (lf 13624254603)) (node (lf 15772000427) (lf 6715425574329711493144) (lf 15772000427) (lf 15772000427)) (node (lf 5436383245) (lf 9150593986731289870426) (lf 5436383245) (lf 5436383245)) (node (lf 7584194641) (lf 765686710691774472) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220629) (lf 981891930814890000) (lf 7453376416366379712562) (lf 1220629)) (node (lf 6863008549520194945170) (lf 8855274910680699322396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577650887) (lf 909808494965243924) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 8117306059743079727116) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 131954482479168) (lf 1044946171204288572) (lf 1269787)) (node (lf 66524279136309) (lf 9298140892434703007788) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 101161445752888) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 8117306064141126238228) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 8560090981101837107236) (lf 9463472261)) (node (lf 1008894837687255184) (lf 8264979093723850162192) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6778691653) (lf 1008923970718318656) (lf 6778691653) (lf 6778691653)) (node (lf 13282196226605860044900) (lf 134148204101727) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95118293049477) (lf 3539297) (lf 909818389563260966) (lf 95118293049477)) (node (lf 59926403964941) (lf 9297996766251510611992) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 1004403881100640264) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 828737105475076104) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339658901) (lf 1080971123154092056) (lf 1044932977333436466) (lf 99516339658901)) (node (lf 33538930286629) (lf 1134992876326518812) (lf 33538930286629) (lf 33538930286629)) (node (lf 104575551798932480008470554) (lf 891802892548751396) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775456441) (lf 8560090967907697573900) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1286173) (lf 131954482479188) (lf 7748524331441874059332) (lf 1286173)) (node (lf 8120639513) (lf 98961684168756) (lf 8120639513) (lf 8120639513)) (node (lf 843877) (lf 127550328922172) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 801722101559345172) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 90167201726500) (lf 9597689991)) (node (lf 1026919682161262724) (lf 8855364976076177129488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630405) (lf 8043744299713359953998) (lf 1630405) (lf 1630405)) (node (lf 16846250187) (lf 6567707497755597504520) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3506545) (lf 93463857561642) (lf 13892706443)) (node (lf 95119165653132) (lf 1116976278525345816) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 1099000913752653832) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 8117477194329896861704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429659287) (lf 1116987276527599660) (lf 882806689282687032) (lf 14429659287)) (node (lf 101716973625493) (lf 9150395803058917769260) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555817045) (lf 882796792805621798) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 76973062193164) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521223348365) (lf 1117015865977405536) (lf 8560235113882099269700) (lf 88521223348365)) (node (lf 94905178124558541550665754) (lf 8265105214304626065460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 1044957722250641476) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 909808493555843092) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10268778631) (lf 3375437) (lf 990882084149657636) (lf 10268778631)) (node (lf 466981) (lf 6862891440528599253016) (lf 466981) (lf 466981)) (node (lf 981897982089117834) (lf 1135026961187029076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503521126143666995278) (lf 8117306057544056471560) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 87970662170760) (lf 3441021) (lf 828760193340211250) (lf 87970662170760)) (node (lf 532497) (lf 774704902110019612) (lf 532497) (lf 532497)) (node (lf 51132995625029) (lf 990868890211549196) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863540) (lf 9003056017858387312648) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330428900450345582600) (lf 107214866481210) (lf 9003002001051137835064) (lf 10330428900450345582600)) (node (lf 101717107957911) (lf 981879282807078956) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 122607492366386) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 1044912086343876620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778267) (lf 6862891436130552741904) (lf 990902974870585418) (lf 778267)) (node (lf 68723570860085) (lf 8265069186607118663734) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564517) (lf 945866978798223434) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 8560199058696801173524) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155659) (lf 3277077) (lf 1044916484390387732) (lf 155659)) (node (lf 1319063) (lf 8855139796094808195088) (lf 9002956974950468698186) (lf 1319063)) (node (lf 35738221977629) (lf 8265123229802647207990) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547845) (lf 111057922941002) (lf 16443547845) (lf 16443547845))) (node (node (lf 684626317392527492) (lf 3539279) (lf 9002956954059747770404) (lf 684626317392527492)) (node (lf 7046733833) (lf 8855139800492854706200) (lf 7046733833) (lf 7046733833)) (node (lf 6241787979) (lf 1135043453861691476) (lf 6241787979) (lf 6241787979)) (node (lf 16040943823) (lf 6789149491433807593480) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3408255) (lf 945853783786094642) (lf 5570453523)) (node (lf 32439284441139) (lf 9297933718055750565916) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 122604942622732) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 7748299120674179547148) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416393367) (lf 1116999922454822970) (lf 909834881834975292) (lf 12416393367)) (node (lf 135801968418967) (lf 8265069181109560524844) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709890977949) (lf 122607492530226) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 8560280119092047478796) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 8117315080136474017828) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 7600869285471334072336) (lf 990907373990936658) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 963883575726948416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 122609640243282) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3391835) (lf 882796790993616934) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 9150395792063801491480) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6241689613) (lf 9298276037806919712880) (lf 6241689613) (lf 6241689613)) (node (lf 16175186152) (lf 801715505831755784) (lf 16175186152) (lf 16175186152))) (node (node (lf 46732801187861) (lf 1116999919636250640) (lf 909824986633027634) (lf 46732801187861)) (node (lf 1482805) (lf 1008892084880932892) (lf 1482805) (lf 1482805)) (node (lf 15101255833) (lf 1004423673115541524) (lf 15101255833) (lf 15101255833)) (node (lf 70926621122665) (lf 8560036924712169029644) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107389979) (lf 963883583041880142) (lf 127550328799292) (lf 6107389979)) (node (lf 8120639543) (lf 9298239971626505338924) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 122607895412792) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 7231871355800711905300) (lf 974959) (lf 974959)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 7453313358275015016484) (lf 11074117765)) (node (lf 1368227) (lf 79170474868752) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1080983764853276736) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 6789032397843495747592) (lf 16712016101) (lf 16712016101))) (node (node (lf 774704907278172292) (lf 3342691) (lf 1098969576328790054) (lf 774704907278172292)) (node (lf 7315365933) (lf 1008889885857677336) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092016033906830) (lf 1004411577682149384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 1044909887320457224) (lf 16846315731) (lf 16846315731))) (node (node (lf 810733705035423890) (lf 107212853215260) (lf 101160438956088) (lf 810733705035423890)) (node (lf 64325255864341) (lf 9298122869240100470812) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439131) (lf 1004418176631062564) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712114409) (lf 7453313345080875483148) (lf 16712114409) (lf 16712114409))) (node (node (lf 51131384569877) (lf 1008923975214694486) (lf 7748542345840383574084) (lf 51131384569877)) (node (lf 101717040857240) (lf 1135006070465888308) (lf 101717040857240) (lf 101717040857240)) (node (lf 843811) (lf 891820484734795844) (lf 843811) (lf 843811)) (node (lf 8658067569) (lf 801722104780570644) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 8117450188125295378468) (lf 13355835527)) (node (lf 15503515783) (lf 1134986279256752144) (lf 15503515783) (lf 15503515783)) (node (lf 1613961) (lf 8855446074954330406990) (lf 1613961) (lf 1613961)) (node (lf 8389501035) (lf 7748299118475156291592) (lf 8389501035) (lf 8389501035))) (node (node (lf 1140957193) (lf 3252619) (lf 882798990822244394) (lf 1140957193)) (node (lf 16040386703) (lf 9150548914451132366872) (lf 16040386703) (lf 16040386703)) (node (lf 102158438002440724053245970) (lf 1004393985764278284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676543674628493180980) (lf 990866690986868744) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429905047) (lf 1080971125033140276) (lf 909828287046959160) (lf 14429905047)) (node (lf 1098979476296319140) (lf 8855256905078282829868) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 1004418176765280294) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 8117450174931155845132) (lf 16846315739) (lf 16846315739))) (node (node (lf 990879889489084564) (lf 5756068777307456864272) (lf 9003002007648207601732) (lf 990879889489084564)) (node (lf 138001260044443) (lf 9298167918430513791028) (lf 138001260044443) (lf 138001260044443)) (node (lf 1597603) (lf 1099000917779185732) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 1098959680723976212) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 8560235087493820203028) (lf 1138821)) (node (lf 1269903) (lf 6715389541134645952528) (lf 1098989367538319434) (lf 1269903)) (node (lf 68723839311901) (lf 963872580610555962) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 122609640030288) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3342673) (lf 9003056033251550101540) (lf 2885804043)) (node (lf 7046897673) (lf 6715389545532692463640) (lf 7046897673) (lf 7046897673)) (node (lf 7315480645) (lf 9298140915524447191126) (lf 7315480645) (lf 7315480645)) (node (lf 1958095) (lf 747672310303211528) (lf 1958095) (lf 1958095))) (node (node (lf 14161191059) (lf 13086916643) (lf 7453367409167124955186) (lf 14161191059)) (node (lf 100617462112403) (lf 8855247889082935050268) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135043605) (lf 1004400583371014164) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 9002677717688710758412) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094446217) (lf 5637693504) (lf 1044942872669356092) (lf 101715094446217)) (node (lf 1107986675685277846) (lf 1116987273641623596) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123160135155868) (lf 122607492759602) (lf 123160135155868) (lf 123160135155868)) (node (lf 1153060609606975708) (lf 1098955282677858316) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 765702100633337892) (lf 4630585349)) (node (lf 6510092321) (lf 9150395787665754980368) (lf 1098993765584830546) (lf 6510092321)) (node (lf 614467) (lf 1135020364117164096) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 120953527591004) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020136461) (lf 3318163) (lf 7453367402570055188518) (lf 3020136461)) (node (lf 3020251149) (lf 8264961083723387158552) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 1004379691844468744) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 801715507710803976) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840614172431630340) (lf 878304192119652376) (lf 990889780731052082) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 7896134290838605381660) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040033) (lf 1099000914557960212) (lf 2040033) (lf 2040033)) (node (lf 13872496543863466164280) (lf 765688907835981836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698127515) (lf 1117005970372755534) (lf 120953527566396) (lf 14698127515)) (node (lf 66524816023605) (lf 8855256909476329340980) (lf 66524816023605) (lf 66524816023605)) (node (lf 12986944728738600452128) (lf 122608700391484) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105591) (lf 9002758786880050085908) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 828752498637864996) (lf 13221798021)) (node (lf 3557138469) (lf 1080943082922835984) (lf 3557138469) (lf 3557138469)) (node (lf 12027736550504384708614) (lf 1117024657037197376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 630578719991365640) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301723147) (lf 3260781) (lf 9003056034351061729318) (lf 5301723147)) (node (lf 59926403915789) (lf 7896134288639582126104) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192783) (lf 1004418174752014344) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 882780299124572168) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 101162318004280) (lf 1237015)) (node (lf 64324987297813) (lf 9150593952646429409308) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 122606553235492) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 828739304498331660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280084) (lf 1135024766928781398) (lf 9002920942854914785348) (lf 85837127663781805736280084)) (node (lf 136351858475160) (lf 9150512901047276126260) (lf 136351858475160) (lf 136351858475160)) (node (lf 1925349) (lf 1004413780731969604) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 828743700665794580) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 891802891542118436) (lf 7305658333200028598407)) (node (lf 7046750245) (lf 8265123208911926280208) (lf 7046750245) (lf 7046750245)) (node (lf 1663051) (lf 981902372551442516) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 6125057697579801018376) (lf 8389500973) (lf 8389500973))) (node (node (lf 82209907356971112272592904) (lf 3506553) (lf 882798992701292586) (lf 82209907356971112272592904)) (node (lf 15973269646) (lf 8855446045267516456984) (lf 15973269646) (lf 15973269646)) (node (lf 120410953375891) (lf 882782499154460684) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576181) (lf 8117513223126915891208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301653) (lf 107214598209590) (lf 1044936275599687736) (lf 31337759301653)) (node (lf 1098979476296204436) (lf 8264979109117012951084) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718605853) (lf 122606955495466) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 909804095912099852) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 7600743184681767469072) (lf 909835981749305414) (lf 270363)) (node (lf 137451504222362) (lf 837769590544482358) (lf 137451504222362) (lf 137451504222362)) (node (lf 7852597349) (lf 1004418178912763974) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 8117450179329202356244) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 9003001981259928535060) (lf 1138823)) (node (lf 1826959) (lf 774698306382430224) (lf 1098993765584617552) (lf 1826959)) (node (lf 95509714830349899919687708) (lf 1135009369000771642) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7047274535) (lf 7248535632) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3293523) (lf 7231925408891845099558) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 8855211858086892765208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315480589) (lf 9298239994716249522262) (lf 7315480589) (lf 7315480589)) (node (lf 7584211049) (lf 747672312182259720) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161240211) (lf 107212047908880) (lf 8560172053591711318066) (lf 14161240211)) (node (lf 133602810945683) (lf 819740899725983772) (lf 133602810945683) (lf 133602810945683)) (node (lf 14430134471) (lf 882786897200971796) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 7231862344203410636812) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458905) (lf 119859854393408) (lf 111056043720764) (lf 12416458905)) (node (lf 35737953558581) (lf 9298122878036193493036) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553499295900) (lf 1004410481391730744) (lf 138553499295900) (lf 138553499295900)) (node (lf 139105000128732) (lf 7231862348601457147924) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 6789203550022498926628) (lf 2483200005)) (node (lf 10805780625) (lf 9150404794865009737744) (lf 1099005860212736104) (lf 10805780625)) (node (lf 1663171) (lf 136347495596096) (lf 1663171) (lf 1663171)) (node (lf 7584161895) (lf 127558314983528) (lf 7584161895) (lf 7584161895))) (node (node (lf 86321394720901) (lf 3473761) (lf 882796793678037030) (lf 86321394720901)) (node (lf 59926403964965) (lf 837753097870065688) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 1004392885984198664) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 828737103596027912) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 963859940656201752) (lf 945853785531105330) (lf 99516071190675)) (node (lf 29140480991253) (lf 1008892084881096732) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354475983000) (lf 122606552842276) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130805) (lf 7231925394598193938444) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698111115) (lf 119859854393428) (lf 134148204101692) (lf 14698111115)) (node (lf 4362543129) (lf 8855274923874838855732) (lf 4362543129) (lf 4362543129)) (node (lf 17248821469) (lf 14965932092) (lf 17248821469) (lf 17248821469)) (node (lf 2056431) (lf 8117333085738890510356) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 90165322678308) (lf 2617319431)) (node (lf 810742502000967812) (lf 7896134284241535614992) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909063) (lf 981897974504915022) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 9002641686692668473352) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187983) (lf 3441009) (lf 828755793951522858) (lf 1187983)) (node (lf 11611226276) (lf 963853888913047576) (lf 11611226276) (lf 11611226276)) (node (lf 6510223377) (lf 122604674187272) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867093) (lf 882780301003620360) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893331) (lf 107213926957100) (lf 7748515317645549535288) (lf 10268893331)) (node (lf 99517816152213) (lf 810742495222071340) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 1004400584578973734) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 945832893065166860) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 1135026965952036954) (lf 107759387934788) (lf 86322065875085)) (node (lf 33539064487963) (lf 1080962874132299828) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 828743702544842772) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 8560199067492894195748) (lf 9739988966106397196292)) (node (lf 3825524745) (lf 9150666003643397701648) (lf 3825524745) (lf 3825524745)) (node (lf 129207314800843) (lf 1135024762163740756) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 7231862342004387381256) (lf 7584211047) (lf 7584211047))) (node (node (lf 720655664502898824) (lf 3375485) (lf 1098971775352045610) (lf 720655664502898824)) (node (lf 925741) (lf 9298275989428408090648) (lf 925741) (lf 925741)) (node (lf 1089988771729391762) (lf 76972189941772) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664461493) (lf 990866692060708872) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330428900450345598996) (lf 1080971125167358006) (lf 9002956965054864048184) (lf 10330428900450345598996)) (node (lf 93696104730989123407855638) (lf 927836086473326636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 1004403883919212594) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084797) (lf 9002920912068589207564) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 221207) (lf 9150269686876188377104) (lf 1098987168514834502) (lf 221207)) (node (lf 35738222026781) (lf 1116992771199598646) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1099000917913403462) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 909808493958610964) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 6789149506826970382372) (lf 1335435)) (node (lf 2214830097) (lf 9150359758868735950864) (lf 127550597431376) (lf 2214830097)) (node (lf 516155) (lf 9298167921729048674362) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1004423677276291154) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3424599) (lf 828753596270444582) (lf 11476787339)) (node (lf 102815948431499) (lf 810731500105793560) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315628113) (lf 9298167939321234718810) (lf 7315628113) (lf 7315628113)) (node (lf 7584161873) (lf 9002776794681489833992) (lf 7584161873) (lf 7584161873))) (node (node (lf 29138736029715) (lf 1008895936393117712) (lf 891810588123512882) (lf 29138736029715)) (node (lf 8929061901273753084066) (lf 9150422815860589019164) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14430036119) (lf 1004413777510744084) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 8560027917512914272268) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 136352529055808) (lf 111057922768956) (lf 3959660571)) (node (lf 4362543159) (lf 8855446056262632734764) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 122607895183416) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 8560027921910960783380) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 801730900873592868) (lf 10000343173)) (node (lf 303139) (lf 8855274904083629555728) (lf 303139) (lf 303139)) (node (lf 5704818693) (lf 1080981565829988416) (lf 5704818693) (lf 5704818693)) (node (lf 136905372803303) (lf 134155384815724) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6346382602072256233604) (lf 3162467) (lf 8560199068592405823526) (lf 6346382602072256233604)) (node (lf 4094009381) (lf 927825091357048856) (lf 4094009381) (lf 4094009381)) (node (lf 131405532717199) (lf 74773166522376) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 882780298319200264) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 1116999920173121560) (lf 9003056040948131495986) (lf 99516071190661)) (node (lf 33538930286613) (lf 8043744272225569259548) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 1004411579561197604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130745) (lf 801717706734059532) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537051025429) (lf 136352529055828) (lf 8117459212916736180292) (lf 33537051025429)) (node (lf 101717107974297) (lf 963869282075672628) (lf 101717107974297) (lf 101717107974297)) (node (lf 942181) (lf 7248273468) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 7231925398996240449556) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 1098968476816998436) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 9150512881256066826256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637995717) (lf 8265105228598277226574) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 6789068426640514777096) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171591) (lf 3178869) (lf 1044928579018129450) (lf 1171591)) (node (lf 11611177100) (lf 1134990677303263256) (lf 11611177100) (lf 11611177100)) (node (lf 50033618231379) (lf 666609717040283660) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 8560199052099731406856) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 1116999921515298860) (lf 9002893914660080746552) (lf 12282159251)) (node (lf 134702591025317) (lf 9297969755648862617644) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321755) (lf 1004410480183771174) (lf 6510321755) (lf 6510321755)) (node (lf 16980599027) (lf 1098955282677465100) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682645) (lf 1135030264486920288) (lf 945863681135755332) (lf 121506840682645)) (node (lf 94905178124558541550600218) (lf 8265123228703135580212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 107759387836479) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 81369229656084) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 84122371432581) (lf 3457357) (lf 1044925280483409956) (lf 84122371432581)) (node (lf 303113) (lf 702645109048705048) (lf 303113) (lf 303113)) (node (lf 1053955576127045770) (lf 1080987063388209236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 8560027915313891016712) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3506557) (lf 9002839868166017318962) (lf 1204243)) (node (lf 925761) (lf 774704903452196892) (lf 925761) (lf 925761)) (node (lf 64327672045651) (lf 1004423672578670604) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498612) (lf 1098953083654602760) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 84122774184073) (lf 927848738104918074) (lf 1044936275868319800) (lf 84122774184073)) (node (lf 135802102669491) (lf 1008900880973955116) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 882803389875388466) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 76973062357004) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 188431) (lf 702640711002193936) (lf 1044946171204337738) (lf 188431)) (node (lf 33539064438813) (lf 1008906378532257846) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 990902975072010314) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 909808495837659156) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p35331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc62cd87cf0b621cac9b7c8b511d723b4475536d8b36088c2ba85b0a6d70ef41d383b915554da61de83b912614d9e61a8c3f09be311a9b2c6250c954d8e24784a91eed3be63058ef8a6c320d4432535fa02e479c282922897ef10ac01c812f260e110227bc6cb09ed2ace5fb8ab2a6bb4d444a95331a6622cac58f83f516094d6e0d580b503c943263ed87909f5f3ebc864850521714d666978e290a0a379a9abcfe7235a14148c944f7823213da9aac57f0ae22d3a55dc3f715754d4e4cf83b7127d3d5e7ab8f010a0a3d429a8c99f07ee261a9a7c4370cc217a2998d33117060fdc5b9401b8bb6006c134534d840a08340cd534b80820184043483390ae20ca5fbc3b7074a2fda9a4c20b042a066a9a3c04f08892ace559839f15954d1608784f8a6874cdc99d53418032021a99fc5a70b4614da99ec325004e0a8c0da83eea677018413453398b4a169c27953378c5a18a43e0533585320faa184c24306114cce118819aa6630ffc2058c14a65f10e408784f6a10b1d941f64f9da10a3e6c27e8f9ca10b142c2829084a56f1f6c95b532d887213da3ffc8af0ffd4cae8e191cf09624762994c76507dd4c9e33080a7054d4c963e286d90f0d4c8e11980bb01f53cae7998f2b05623d72799c2c7055a3cca92dc2c524b54c86175931f8d1a1a242f4531b8482022c14b5319a6324c6c7b3848f1f114c6e98c931b091a3daa98ec5f108814c6e24993199eea3dcc2528f60a62f128424e848b23914c5607580ed1c8d2ec692f9315262e2eac1dd8bb0a62f0e841d48bc4a62b497c5538a9d07462a7a989c04b02854c4674b82751df54c3e24a849123c94c361208095052d21b6457886ca617182c027825c901322bc4045309808e095a983c86f1017215c4054ef9809e0322777ceef1df2140c76953058bae17643b852678c5e499a981c127039d4c0606b80faa5ff1f2c2134799817602d43cc8065004d4bde122836325ed4bf641a8802a5f74b4c3ec87c08e9f10d42d485a708b5096e11d825a8e7b1cf43a787c0852b025414a483591e620d297cc24506ba4bde025825ca5eb08dc979c0d901ed4bc697885fd0bf247b2978d06b0bea41b2811c27f04e6408a977d2ef23ae17ec91152ef8bea17dc8ec44fb823213ea1bbc42106ed4bb630280c8a5d710d403380e308b54ba6013926d06360e3a973c60525cb0b4c971c04701914b8604e847ca5bf06bc0d5847ca5bb169c93792db804e06a410c52d98b3616cc0e692d791664b5647d8812a5a71d843af85e884b7035c07e40c9848a096a062c0c5001e0322968c09d08fd499e1239266a5934b448eb92c923894b469688491091e3dfa968d20109523dba00fc65d08fe11ec00f87670bd14b3e7678eeb091e3b6a966c7630b121e52965c1a10a814b2624b848f1ec5130e2d480e309854b1e04e8480a58b16243cb52c39d9e3bac2548e4ea5834b048eb84a71efd4b0625284ab1ec54afe7bd921b0952474a07cc0d701f14af642f88b9917622e295dc04524fe009a95cc75d034e0f7295bc67f0f814ad62d2876f0f814ace3658119064107b635d85e90e2a1bfa0f5c1eb040a07b230ec33b0a1e040c098405b8c3a016c22747f991ea1fe2958c6850d514abe1a582cd04a14ab60de8594a55706f429c87730b294aa63b287c0a54f21a4466c8e711994a961a592a38efe1b9a3f8c7f111c21b9a950c72102ce0e3a94fc18902fe086294ec5e30ba2111294dc507020a04c294cc5fd069e094294bc131252b209c403c8d5100d4a4e39a87410f814a460a9870b251f05ec398928d902222ec477528b8d061aa2944c68505dd4a1e21081510e1a0de4398883f120a23a2942c7630aa905363028258828f05340088146a507026c05f473b8e761d343e05279886e49e2940c625070201a413446ad8d5a062c0a146ada4fe08640c081428d4f1a9c3d886aca4f31984053847e8edb1db41f54005800a000c93c527f8216042410c527d848a0d7412b527b8c064232261c68f098548fe2d4868f098d1e660eb81dd016a0864084923e8f2f1e5c3d68798a47f091c060802703ae077491f525584960d6c92a52798d6e0c2293bc5a9098521e6935821890e322bc43c47e98fd221c243fc8db10fd49d62199274905b23cc41648958caa194c87248738fe2225241cc7f110711fb63f68872a4eb181c2225273906e20be473882e84bf091412f5271821e052a400c8b711b62002937c16102ca009a936c16302be009a935c15902ae009a934c763035e1552933c06d04d14996423890511ed498e1a9810d06411c0e14d82ec8dfb1c0c2e886fca4c30eac1d9839917ed497e92f9261076a0e745555261a4be2fdc1cd8acaa4bf0ebc1cb83ad1565497616182c105563cca92dc2c9055e438292cc69f0d3a45fa92bc4a51dcd495608686c10641494e103820d03d149460d581af0901492e92591670952454a925c4970922457287ed24b24a243f419a9172a4a30d041949134a49744148a3832f2355491e104820f03d1491692392452496417c195910aa48f491c1a08329067a4102927c7ad249b06b41f6524b865e0d1481c5249886e10cc8c991a1091a46c2922d245248f491c19a834b206d491e828833121fd491682190fb06724542921c69d0d3e46ca920c7b300ca48fe0348218a47b0124222523b808a052a91cc22f084d) (ReplayFast.packedGroup 6 0x50de3b78558a86b02e40598026a867165c2ab5431808a0302a17c0d501f950b606b942b85320bb2a02c6690f8e160c0d0875908e21e24a028540a85320544078176a84f1e24a12c8191201508e11d80d901f950860d38540a83f0bcc17e8b5d145e507606b9322a837056c1c85419810a4ea2a0bc085154d505622985e8a8271f242bb866f27af4f5c2d95411846a162c2dd540f835e155aa06c20f01ed502e3ac8540a8130a1c775540788c603f2a02c85711fd4bd604292f4a807114491f54018246073a9ffc85f117216d29fec0d705d94fee020825ca7f34b5c0e853f781ae4f829fad2bd0b654f9e3eb93e6a7e7074496b85b2a7e31f9c43253ef847616ea9f6c041279d4fae408885ea7d3060c10c53e7876e218a9f2c2ff05fa2fa451793e381ae0a649f0c68505d94f7e34782eca7bb21cc43553db8eb214fa9ecc8b5113e144a9ebc78927ab238445953d390da207a419c83310414f4602593cf8c0a09729dec8c311614e063fa88b0a6f7017402f8218a6d31fcc40f53538406231a9a1c68309894cf600b8086a63b17ec9d2530f91aa172a97fc6830d4522be3ac88aea5b3010412b52cb85de4a24960c68d0c954afe42687c90af622e49e552b78d0a0baa427c84f11794a9608c86cb06454a66006801902954a1e05480f8a473092c99e4799808a1e62859c24727793cce38593809567091c9a1490d84464b62485c247272924261628f328b631f3c2d849078bfa4a92482c3a9250d240e96092be91f70bcc85948f98b3a4dea47ac497261d23ce017931c91db1d8495b48e7a6d24d4a222c4370889236e9b58ab29177107497f42958cae0a52457c59d259522b601b9298803f10dc00f461d80721872149c24105250a5e12082968b67166c2d94449885a1122227c42d089d0de6210837886eb10841ba4251847e0942185c2430615218e20e9238884f107421344e78862139a225c42d08951136216844c89c710c427144eb886213aa272c43109c914f62ce853c8a8316742a044b98b4212e240ec863103921864318860909f218c427484590c62112101c8bb0405205e45d8816910b22ec4424857917622b2408c8bb1021002e42b800a90ab215c42a482b90ae20aa41ec85710791fce45787f2912f22bc44b48d991b62362441c8db1105227e476889e91c323ec47c48a791f6229a424c8fb1091230e48288c28feb24143fa48a5920a229244dc905113522064828880908f2414423483f920a20fa46ac8d511c1214e46a8852911b239c446467d91ea19f2445c8f5111522fe47988be8fcf23cc3f3489191e622423d5c90d0f55234e48387aa918f242c3d548c592121eaa461c9030f5519f6469867c8b97230c2e548c19182172a45fc8bf0b95208646385ca903f23142e54203903e080a40ec8210405206e40e82028feb206c101400b8fea002a3f9c7f300151fbe3f7800a8fd71fac00547e78fce002a409c2230b3616cc45988fb1026067c0e788f90eb61e1c4588905108e0cec1ee52af847e17d495753cd809a4e621f0c41f07c10f7620f83dc87bf107c1ef453f8b3a14fa289c59f0a2514562cf851489d310c427453cb8b3616c22d6c59b0b5916be2cd85aea71b08bc9c652858b4a4a1299dc247267548f6219923ca68f10cc9a3534f84924d3a9a2c43926894c261229308a61b195c98652df886e4b7a970c43725c113ee36584faa58f10dc96352b9883e4ae20a6c24502994b4621b92d080b710b402d529d80924a7293dc60b24f549a62c49268a4fb012c93e425d848a097212bc24504ad09661228258898f16a426353c9886e48f22a8c5a50aa14e662198444890710dc241447d886e11f223dc43708f5498e1259262898316a426044c58b521312279c43909e509a61238268854f0924153431d84960c72190c24b064113d621c84f48a43169c290432584960c9218fc24b063d0c8e125832288b710d422d447f886e11fa240c437090113e621c84f88ab316942ac45558b4a15522a9c5a50aa5155e2d28556a4a310dc92845bb8b4616ea9c8c43527314ce61e19390a64f10e499c45e784924c9a00dc5e700354bde30492f6a617091498552b384964aca940c24725014f1e0269274a78b040c18492fd02614f0e0bb93c1916a203e476880ea77f41142879050a77b09a431482eca7770ba406f80d7010d4ee601c8440a76f00e408293b582624ece9838440a763210c450c8bb114121064768840a75f1a1435253ad85320fa29d5c0d7275308dc07e53a7835a07929d2c6e5274711049d0c86d11c53ebe0818bf69f4f3e9c7d7539f9012238a9cec62d0c4a1d529cdc7c105ce08629ccc06d0c5e116a9cbc24b0eca1d7c192539581be036c0134441885611029c9c0150ba603229c8c717271f056c1c7538d8b361f5c2d850b385ea0bdc5274fab8fae15d4091936d25ae4e1227bc43909ed3e9e7d38fab0a1e42ca7d3c5070a063e9a9c5c0d725114e261228041267617340645387848a1894976800d04d14e1611083f7033e073a8edc50723b54e0e287850723b94e063e7859f26f6137c45288a7120a23ec458889d0b6207c4289537f8f9e15d49b6937d844622f40e7881990c620629bdc1a70eba137c29f5379810a08dc0cd53778eca0faa7cecf9d20ca3e5c28090668b6b166c2da46818d0219fc2f4537582b60e2a9b9c2230aea)) (q (ReplayFast.packedGroup 6 0x1894ac84e5d9cba0ce419d8e589cbb39741a78e7085970b2c94b4897912e20eaad1c7630aa156862ec8268a52f0d240e1929704a1567e3308480ab3b05ac29b559b8ec61f020c3c197030e0862accc58d035e165aacbc1af0ab14ab63b992acab2b185402c844cab270d3495181c311c6202494d559186f609a2ac7c37b064156363da87af2b171bdc3c85589814a029c1f754dd8e425372ac3c03b04a10a7e14f81b507d1208e08383310616208c12854b986b652e2ac2c0450296007406355838a864d12ac0c8d52aff0c2c30e84030dcd55f6213956d0e5955ee3ba87792af3230cabbc8e90e6155d600e80c2904720d44115573820e1ae42744007800e0c2aab8c74b0dfd55be3a586fcaadb2184478556b91aa233aab4c30b107a2082ab3c83510a155962078b74aac7173c2ef86f8aac3040c01c812f25fa0c22aafc7e71005557600b80c2aab7004400e80c0aab31d4c1e7555781fe2fda951c5070d6a4a8aaaac5030dc900061ea8000aaa71afc9965551820a04ba419c0e50181207e438881e8caf195c419930caa9f0f545b6554d8c120d8c12f554b821a0c92aa4c15329b2551e9468176aa8b150c2794faf8a1e3ebaaa1c6bf265d55062eb860f25a212bc226553f8caa22faa9ec011273154ee3f687eaaa73005c06044498c2a1122a9bc543258d54d6303923c9087210c4088176aa67064c1e755318d7e1be2a97c1190d960c92a96c603247954ae466867080030004001829724e60c2a5ddc3f717754c6e1ea865526354ec630086fea477078c91d4b13a76253fa584cb0b16120fe458955298c2a549e02c844eaa4b1ae408384e6aa47043c0a455218c0e547e0219398aa3b1adc372551b8d7e4d129ecc50b0a0a4f649c655198082545e304825caa2b102445d5513883e1d6c4615511907e2162a87c249048e0baa278c4f10a41543626f84710aca4812362c6c90d891e263ad87888e07009c9ca8702aa171f8c9f75509a6de1ccaa0ac4772829541e3d787bb0d49541638581530a2952a63e494a880ff01fc03c8026aa071c7c1c955018abe11c426491fca4831ec492082eea9ff1c440aa8378a9fb15ec0e854fb82a61c2c28954f9a0ba09fc76454f790562082a7acefb04fe4232a79c5ff08812fa62018be8a9e30a2c13e908ca9df53bc146827f209953be75d82811ce521162da94e5108a22f2a76d26d004e0c3c1c754eb86260fb295dc09b04924aeaa74c09b018d539e11181a10ac64fe69fc93caa9af0ea4a6b54e5875205443868378a9c70b241618f1ea9c342341608f8aa9bf1b5c9b854dd82ce1482a6dc22902f55366385872ca9af0544a6554d583520792a69d31911ea47242549208a9a3045c0898218a99f15dc2bc855f169553362bb85790ae22cf2a65c7cf289708a4a2554c9801a005c0634a73a99229cc2648a5ea993135c2668c68a98f06b410c54c58b0e16eaa61c1ad07dd530634780e3098952fe9d086dea9570c9ca55924490b7212442d4ca3994629cc26a8a76a97b06b48424ca389ae136465154bb872e28daa5cc6c10dfd52de0d08569260552d60d69328a967037c13182eea96321cc27440bf807a02fa9c0c59b02a64e042da54278d1e509aa57c7590f1150a6a1481d4969f15dc2c18b4ea95b1ed438d8721265e1552a55c10d063952a69e593d50f0d529e42287aaa7af1f249eb54a5a72a0bbaa47c439086e154aa13c0e305dd507e26185e7154d2f965f2817a910f20744435417836608629f2c7ad0f62155c9efc20f24ed4da6a1281d097d3067c3ad942703a12f96407881a979f064c0a34bc580ae185c9b44bb980ea4f025aed4250f0d204e2bd88129623083c2ab4aa781c64f7a517d48f17d22f945e28aa7145e2f1420583f716ba4f945dc4a2f978a28bc553d41f162128bea528a2f178a15e45e78237154e2fb69c688bd10c24f9a5e7d4a5145e2f1411787d717da13245e7938d01b222f407e8861282e109aa52c2fd1789514611a9450a9474dec01354a1832614da0c7c18f007e527e9bd8086a93b4f549e5549b841e03f2a4ccec9215609b482e53c18446048c9e0936c97db2fb4a0f8bc4a92f06bc2c381e8a92b034c07d4bed97da523ca3d8be8a92306e41f6548d8b9e177c37f4bed96222fb4a46948f17d252445f2cbe529271f8c958549196222fb42c191a50b56165aa47c2ff178952362078bc4a9173dec8d282cb20f952267748e7b04de3a3aa43d0092446143c28391d7242a4a74a42c52309e5520e09181cca903229c459547f902e217aa3ec6090dfd510ea218440a8f71f6c958547980e211b2a3bc04b04b951d63db942aa8e7226c45885b4a8e30184013532985324ca296ec0b725b9514e0cf9452a82f0edca0b546f835206ac01354538806514aa36c1ad265151ae2da93c1a78205f2a34c7af0f6a1e52a33c7190f811b1636287c0a8af06b4a2b54658ec616143ca546390460942a30c2992856083c994545f833e0fdc0e8545d916216baa2dc57b0f9216caa2cc2990f5a1ec41f7820f2855515e14c942b28ab1edc1f754538eb60f7aa28c7e30b75513e09d8135004d50463ee9410a89b22e42d6544b8b6a4f040bd544985d20bbc34482a6a88f01c407e5445833e074496a88b30b5d510e415886ea883084c0cd543f8eba11c42a0543d853a198aa1dc42727d605eaa1cd26d0721) (q (ReplayFast.packedGroup 6 0x331c3a782872bb5585e13483bf2b730f0429b4bc9838e1e04af2474f819e57fcaf8416f86be4c2a067c6150c2e586c067850f0a0a37dcad98dee819f586c01c86150c2e05bc65486130b7a170c2e285c70c1e169c2cc85a92c2e37dc3a5844110ca21bc448880b2c3a4e443a7846300a6331cadc8d5715da0d546f7810509d2139c5fb81310fce06840a9851502e22f24067881aac3b586c01c85bd02de185430b96171bee1d2c2208865106a170c3078d612c3a56e46c186c106aa0c8400c8268ac3b0dc41bd8d8302060c22b0bd61b0072585a655c0390882219441a8103061253945fb4ca98b4e16a465593911951585e2de85c32c2d586e30a861702de16f42e186331032329caed95bb2be600ec6f78df70a06585e31c93a4ac2b2064aed56139ac258460309590ac1f078c2c7560d9b064e446ab416f8c2e18546cc816f2c2537be2d385a91ace4e446f741738b46169c08e93490a6d05beb088aed0c2e18546cc85bd0b86118c6f7960f1a1a5854b0b816f1bee1ca423393a52be105beb0886152c1e343430b8d9908ce57c4576861508c637bcb0b9615020a32ac30985bd0b8617142e3859908822fdc432886f02e605bc448880b09d2139c09885150342228c40e80d117920d64b064bc98b522f22b0cc60906b24feab0bc6150c2e141428395f12a4237dab0ac03908ce57c2b08c6170c2a3664b078d0d2c22358410a87bd071e183c99d86170c2a3664b09c28f198d584630b85bd0c1e169c2d285a927221d3c2318d571972117400c810302ea57c45fb850509ea359a663c5a70b52331c9c88cb8ac1f185c30a8d990c660474a9f960d850a576ab05c7550a6d58262d385a92722356a6ccc5a70b5236649c88d5899e7169c2d48cf2ac0f09bc1438cb8abb7169c2d495daabe71d2cafc55bfab7e0cac19e8d7cab7f36541988d76994f329c6964d1f86f60c7a653c49519c216942d48ca70912348a653d2e11a3d2066a9f8ca7103234b4a9a8d190b4a16a4970848f1a3d206671d8818aa7f20646538dbb83c6168c2d2858e9ae71e442c94ca7903212546708e3b194e182497c4d2783224cfa653cceb1a0e340c3df87b30d4a1a6cadd8cfb0b4e16949b3842319d9328612085ed2a7d20663dc87b30f2a20646508ca706c61bf4adf83630a6a1efc10b820b0422051c17682d303d1329e6538e3f1c661e0c6e24ca7994e1df43c08dc2994f38c43bf8dba9943206424a8d030f7e1ee43d982110d4a329c6508d2719fe38c4169869b1b7635cc1f78c511842108c1f983d52be62faa650c7bf042e1694650869b1a0e0b4c1764d27ac0e1a6c68395e92b76349ab03c5a32c0d55360bb93eba7d6109a653c7bf0f661a940258d030f7a553493e8755194e1a6c71f8da70e522ea417c8c52994f329c2d185a51942581e2af8ca4994f38c47198da30d361ca46534d279c1214ec71348199a4e34b424a8ce10b4a16a497084931a3d1256b0284948f5720643d55605abaa1efc10b82ec9b6f36dc6dd877d09fe1a646425603803a052aaf6c5a70b52185c30a95ec892b12541408d02ac0304340a155ff8c164d1a24ac4951c12122c70c55fd820e0c2a24ac495092e350402595fb0952373aafdc60b273157de31b88beabdb37d49c88d6aabb7185c30a8d31272234fa24ad5db0929346e0f285909a1b169c2d486170c2a34349c88d1a94af12c40748a56892b57b424a95f6abf3064c99f55f7894237eaafac5a70b52185c30a8d63272237a2443c887097157ce1ab835d1aed57c62d385a90c2e18546af93911b9137de2d385a91ada4e446fb55ef821a0c8aaf6ce01092e38c26f8c5a70b52185c30a8d69272237c2af5c6c1021a0d6c19155878bfe561aaf4c5a50b524b82af3d5350b46082c10885a5278e56c2af2c6b5158a4a6a52cc5fb2745295e2d385a50b52295c26f8a58abc70d741e84e3782d638daaefd36f0e615746086804b0291206e44f881a9c6f1c8c99f4e0582a608a43e493c3279537761de92909a0757447028e371a06123c6ee4e2d8b9e0a9a711c0630e9d340e3dc87b30b4616946818e2d1c4538ee3dc87b30b461694716c7910b19388eaef8e231a0638ec71b95d11c0a1ee43d985a51c5a1e3c27f95e18a761df463e54b1820a52c2aefc5a50b4e13d499395dd8ba254f2681d5d11c0a38dc24b95351a051fc63f8886aabb702a4aecc5a3041608442d295b0aba316942d495d125c2340aaebc5a30b4a1632aeac5a50b52029c3308482aba71b0419155d19c6e12a4ae38ddcab9f03a450055cd81d212c44f755cb820a4ecc09555c9aa6a1e42ae3c5a50b5211f423d800f0b9e4e62ae2c4d515a54e7e3ce85b281a3033c06887e695e723ac3984aed8b4e1694ad64adf821a0522562d39f0dcd2ae62d28adf158a2ae41fc8aec95bf168c56f8af30ace2b6256fc5610aba2b7aae1c6c10e0157061c8831eab7f012caa655bd8e664dbc2d655bb8b4e1694ad75313821a4c4aadcc10317ee56de0b5933eab6b143c2828d0919f656ce35f9326ab6307942c755af821e13d2ac0c6b702061104432886f10d620d44059580ab5b10e427d4cf399e64e4467355ab967a158459a55a98ede06e41f755a7881e100c55b40058bf6237c471883510da001422055a58b3615cc36b85b1281b4dbc39652a98fb64aa297ed2fd06154a5e102940c9ce3) (ReplayFast.packedGroup 6 0x184c3a7c60906be1b96023825c8c2718cc27095f3194e041430946378f9e539a309c6332be6329c01c85f10b821104437880b0e96168c2d3861309f65674097461388ea15be1bd8355079113ee27d8d33069235f227dc337066634da270c28b065711d410b82150f7a0a341408cbd1a6a1824030961925ca0caa23ac63308ea20646538d312b76359c27d84e11ada13fc71d8d6889f718cc23a8ca7092a339c27d8d6d2b76359c3dc87b30b4a57a471d8d631ad235ac3c795e089f718cc23a88191a62329c270d5f3050a356223ac5c10c6e11d46af85f10dca35b42b786af0c262fdc19384e10e461bfc3048d31068635642e2960689c318dc23a8d5f0be217043098bf70ade1b946b684fb1ace169c2d2874f18ea138463d474f842a1ef43a58d5907220e6429a8aac8c2713ec6b3856f0d72355c3728d6d0b8208543de816b0c264cfc3a58d5907220a141d28d3106b22eb2309c6e51ada05ac99f874b076235622b7c5c108ea357c31986130be21104432856f1ac6123c6b546e58b8211d46af86330c2617c4220886b11aa13ec6b386370d6a1d3c5fb8e370dc91d3e1a68d5a8adf024421680732baa35546508d6a88eb13ec6b386370b8202442b795211972359401595c71ac611d42f68d6a88eb016421680730b4e16942d484b11346315462b959509c221ec3f6800b08ea23022b7c4fb1ace1704048842d00e616a46b685ef0d6a3594ae38d630962268c2338cb90ade5654326881e8adf00ac048805909f6359c35a85ef0c6e170421680730b4a16a44d1959518ae21ec3f6800b1182022423a84831ac513ee2e0811d012208542d387bd0b4a16a4319843909ba13ec1c9874f1abe119c6b295b3264e13d42b785df003a0e542418d63096231545fd871102aa2c4c289474f8b4e169421c84fb1aae18dc2e085a30c6617c430995b3264e35b4357833b274a2fdc391959c8c6f169c2d281050206359cad68d568c2700e401d88191a6117162d185a70e96066429b45c18502170431986130b8a18dc69d850f1aa518de08e85a30b4e169431b88690a1e4d643a78d6c90d3168c2d385a51abe375c3a7c4f5264e004400c85d90ba2585c12e4637823a08542d387bd0b4a1d3c6af86371bad1d3e08e82150b4e1ef42d2850f26b235b431bc43909f64c9c2b7838f0bb24cea2e2c6130b8204743df821504221ef4ad98dd71a8e359c12286090c6e1d3c02080610b891d3e6d0828f199d18dead9860906be09740238e27095256d2309c5c1023a1ecc10582110c6614142838d3b1abe379c30485c70c260d7c3a5861704ba1b046d780471b020ccc67881e5275e28bc0e1863b161d185e304835f2ae1184e662828f1b2d171e304824509ba1efc10a82110f7a010403080cf0b8b5864064838f0236006c38145c18b82174499386071c76171a2e0d51f0122169c2d293470b8248f42e2953d09e917162e28ccf0a0e579c66e45c5ab8e085c105828719ca35046a380f714ae35122e0c5c50b8214046a38287199d171e2e38e330a0e387a2e3c50d0a0238a22e2d5b30b8214346a9828719b917066a4828719a116f62d1820b04221694a9a8d1a8adf1ecc2d185a70f7a4d24b054515869a2f220d2c35f04b90246048828d198d047e086814a8123118c04882811a7e033c1458d988123118c04882811a7d02466fb85ef012217340398633103201049fd80c9064e06946cc83510c6e1adc08184671b62372421580390a1e047c4328440823f090c41a88bf06160f546b895d5023e37a20d2c3270c66206408e8df70bde0e54394836915da37bc21886b50a0e1b940d288de86570e3c85941a580e606946b88ca11be90696aea82d31bd237d424b8cf2823f194c6fa40919c460242067c35f2a3102463df821705da37b4aea8df5091237a2039c6330c1e185c30a80cf00e6331c711811f1032329caed81a50c6e024419c8d992be637da0d2c60f0c2e18540398cc71c46047c0d2961b1b3106967119612823f185c30a8073198e033c193860f1ac2047caed95191b6e37da08fc337068618dcb088d988123033c319832b065a5852039c0cf0c2a185c31985c11bee01cc40c95db069658246d840738c2a185c2e08df70e9e57c401780cf0b7a170c2d185a50a1e0cec220886510de21ac448880b11aa18dc5768def00e6041409584e9037a18e436f87730ade164c6f840738c2e18542e08df7019e0cec31b8aed1bde1d3caf8802f0b7a143c22088651122170c08f84e902e2185430b874f2be217046fb80cf069a143c08f8091195205b42cc86130b8600bc2de844110ca224419d863715da37bc2738515114620742e285c7034a01cc3f346378b4e16a4b064091805e16f422088650b8a171c02a87e7011e0244afa95d51add170630a86171b0657cc686874b0e9e57c401780cf064e16f42e095b30dfa37bc3b98505088221a446682870c6e576c3048259055219c4af64d838c2a185c1478d988e9f033c30a861708ba1d3c6cc8d831bee181cb0d8343268e576ab0dc0cf0c2a18cc40c95db067a36c26c1c0cf0c660d141a396148e9f1d3c22e80cf064e185430b961b1bee1d2c30386ff0d82360c1998db0ac37033c30a8db7869a36c23a7c0cf0c2a185c3df87b90f6618cc40c8ca72bb656ecaf995ed1c761a8c6f78df70f1e0d2c6db40cf8c2a185c06795f108ce)))) (q (q (ReplayFast.packedGroup 6 0xbfc5c154c58516453aa53cf53091e3d42a4bc0c3018e51ce06b946b846603f278bc49b09463c5aa2fc7b729862c0c2038b80a5d312447ae52a38136030a878c1e32b0942565ad90f116e1414e386883f25453c5634f90809c4f557c0984cab8dba1b6c5d44b73a3da483c2488f8e882310445b9869b04ea0a3465582c705624084171902e9957173c78a90530c0e32ac24d8489094641847138f169957425437b8b5b21e22dc481285d10f6e0b8c65550f187e62e0284ad2e92049414e3db87bf0f621e445d38e3b0efe40b47418fc59f8a404a78ac5cf1cea1a3c84a860720a612a42478f1525a2415284ac63308ce183281fd0530936415a5b9c41120ba1edc3d88275051a40ac1719035055a2dca7d6c03d018532ae1f790130362563a484c3d5207d1c9e11981e488231edc3d8860b0c121e44655869f0e4e09d424d8909058e2e9c71d877f082242e2484c5cf0936128c2448f511c4e461a393ccab0d3e1edc3d886090f22182c2e7872704ea3eb416282ad080a0d44a2d9095055a173c171890921de121434792d121e13eb63db87b10c121e4493e860b1c76104485b90d11f5a12141a690c116b60d4468d47278e4e09d48554cab8f6e1ec4304879119561a6ca2f82c7174e38ec13a877f0822431aa2fccab0c16462424784a90b9e3d548cb8e278d1e4b42655c7b70f6218243c885cf195646a416282ad05ee09d4202835128b6389c84acf2913464252713c2e31c4d1c9e305919124fa3f9401c85eb0c1246dc287844110d6235443288351b8236fc3398261082238cc88486b70676040c3934cab8f6e1ec43048791235209d46558e3b08224312655c60923520a3413a927d0c1618cc31d8cab21a23eb4988834d0082095c1a89099216e38de01c850f0d6e4c72655c7b70f6218243c882e3082238cc71b4727a63a0c2c18486e70e4e1c34655875b294d2dce9c08b730de21e42a2dc7b707da06b41798c51082a2ca25f5c6b702060c2a208c5d10f6e0b8c80983ef06f60d4408a8320880b1014208840d178510165f5840518a150fe5c083ed081e06b458152e99c762e9c9749012a82f0b8c14a9034a74b4e9416382c51e414e9678a82c920b92dce2e68e8100c256441719013207e40d41ea8b710c762dca9c0c5cd1d020184ac882e3202640fc81a8e3b07aa0bfc5b65349846603d29a3c10309c14c6e17e8b80a5d30d545ad840917014a8e474872ca4d33d5416491a8a4831dfc5d34d1b8f6e56241f681b90d1e346a809c7b705c60faa7e2c37b156538de71b869b1c772e9c5b883f9170138de89990f507aa2dc434d82ff2a9e44ca719c5d10b9a0decac880190649389e71382c7055a43d2713d1a9056243723ccc2470f31387e28395e490471ae44114657885e195a381d50f0e0537de114946a9beb08a49c04df18bc64ba228ac5010a2937be1a692a29bdb1f14ad24de98bea564a6ebd4e329c1372611194fc90270ff440945638446158a6dbc5f12771368e15d931a9b43037c9204d99834e50fa2d8c59b0b61365e3e789048e3354d471d44f18e3213c26c1c235298935c611a94969ad7088ca2d48f3885623ca14ac241052922b611f88ac90c71f5c4314d6980824bb26b3c11d2a7d359606c93429ac716949344d61840a083c07d456f8a0e15ba6afd4ef04fa0a2c73f4d5b8a8612026acd27f0295187e30f86210f81355e36083550dfd355638683769a93026c04b82ec9a6306bc2aa4d1b8cb2120a686c067043133ee14494ee99e708cc06a821899cf1424287901299a3334489f834f1f89334619c83372035331e3628322997316a406c82189273091c21a862f25a5158e2b193ca926f24dc49c85e899530884115822713cd31ee63d84a5091e466a63dd18d0926461a62bc59b0b3e324a585cb0b18ae2ef40908ac098af049c0918a9e961729fc585812516492fee26f856920192f261f983f716192eb633080a70b12120258bc6870bd12c4e36086f8957302942a584809347026c15348a38b4a505a434c23b01f5171e110945e8b831f3ca6c45bdabba13d22b7c037069e5792270c6b7061111d63e7822928e653ea165c6c10df504ae09595b308ea18cc165881925ee17042708dd70b8e0a3466244e1a5ee18cc40c87b9042a168c2d3820b04221ef4a90930b02de0d649a4838f07da14dc37985bd03ce13841478cc119a22ae40e383a5162d13862d185a51b2a368c0e3832bab562cda165c12b09c20b2c3198495194e57cc1958cea859704ac2e082cb050254d469d42cb8ade17cc14380372b6621a4a908dd71b5e33c408282ca90d3333c0828b128adf082c108811d03ca085c69d8d3719ca54840e18cb701ee573c6a244e1850a0a3c69d9521196d04ae31984e110d204ac142856f10f71254672456f851e17c431988190b8200e4082844110ca21bc41a880b0ade228ca8c9619064e35f443d8ce891473304657833f10f515be08286b9065a2fdc1d28308825721a431988a32be6329c08285c10e96138423a856f007217c4220886f10160a044d180cf06be0f440b58bf702562eb41468cc0975b070c1998ce8962733041658cae94af18241af82589347339469b84fb10f5228e2708633092a33aa43dc1c3026121a627095b30c66125467d4613913623a2270c28b09c256cc6d0828d199e033c1408d46834b18240d244e189c2) (ReplayFast.packedGroup 6 0x109c42f88b9099216cab05c68f1712035c3eb822f174e1efc11980b1016e562c5b384c90aee16cc45a88bd10822184a7f8863172a38ec93794c683df0a0417f8b7f03de2e12a26c601218d3f163db87bf0f623f120f7c68f16ee133c3e986730cd215dc350944d11b907564528d9883a7074c0f781d48f57166c3d58dc8ac1314c41e8558b8f7e49b4a638219289206a4131802683e31edc3d8958a82fb0cdc756417982fa07c40bc560783ee073aafac2bf05860b047ae55f18f6e1efc3d887bb298a4e6a98dc57b1ad64b5c0ea519d91f6467498d8a1c90271f2440952eba7224bac17455ed94620e7451255e7874e2fd2af2c28b04e240a2a1dc7d12875578656483b5189d496692c91710d3645baaeec2f32bb70ef456455cf80d209a275dd5cf1d7609d474355cf851a09cc8504e6f851209c47374f1185e60bdc62742af9e220abaa1dc227287556d604e80c29e2f3c5c835849d1e4156ae84082c91e35569626f8474ab2731242648c2aa0cf419c83c906b091a422aac2ce6f04ea39faab8c74b07a1531603494c4855f40d41578f20a87f036ca1f4f1185920ac4788555f9cba3a0aa51c7d1044e528a52eca5d099229c2818d081056240c2aa7cbc3277a2f8a602c15302a23012a9fc69b23ad548658581472a235484a88553d9fe2339c80d55218d3e1a7480c5511a0121a6c80354fd8f8a1b6439653538e1a05449a954ef80c2017c1c954e78f9e08a42da54e385fe2d5aa62c38104d13c5678a869d29893c5678a908ca98b1a6c83f54a3a9ca5444213547191d223c441f886106f207c42134af3884e2bcc42e5047844e411aa2fc2ff1521516e17f8b60a87f026c1745429a78616d29ffc5b5024a4f0a9dec22f208d4af60868320a483084c07a50dfa71a4af443150478fae4ffc431502d8eba4ef2789cb5917221b645c74d1b843a50a25bacb7716fa15ac238920888230a349884405882210145ba8d1b058e3c4c82182c7056240bc171827120413c4e15882c70c0a453486f82e304e242a268dc7b1082210145ba87b71a363c4c5c0902d08464134300879124824142816d05b0c02410c5c0828907560edc73a8b5b152e06441b74f138f622dd42e787b7205a50fc30086030f2219a45c28423208a1a3c254848f1e264b44823543fa05a1ec45ba87b7209a108c3348b850f221bc437b909597060ecc5ab502d8f621edc82d86010f2250fa68dc7b10f6e1eec30486050f221d54a1f8b81174e2e9468d84230efe460268dc605077245325bacd1b0c02182482d82c716ea2e04304860120b6181c83487b70f62516c5d387950dee2d6c84a945f080e2c0c5d6902ca8b71edc3b98409081e38ec5ad8b03035a0d541f64aff824a2bfa5bacb751a3549ee06b80f4a05b123c83b4b758c1218045ba4d1b8f6e1ec43c88d1b205a49ea91cc70d0e61419e91c90670926418291cc48f094a41d25bac69d20fd2c1e58383f716e940b6163945b174e38ec3bf8b810ba617443db87bf0812103c17e8b5b16062874a6181ad0466035c171821907da40b41be811106a609cc0f28e83016e4dec91c545b858e50fe3349380a4f7346c93d905aa82f06e42ac538185fe2e1293dc603207d467618082ff1425346e3db87b10f22346a6c9d36f0b69346e302860b0b9e364c16482c705623d6c8c790df2612268c1a88d1b091e46726c9c6050c16173c3db8d9324f60bfc5d38e3b0812103c5ad8b0306a2493293dd18f091e467434792d109523d6a867d0cf04e63bf26c9cb81083b19a45c24405882210746c9840524f6413c9c082ad206a0b8c138902aa703413c848834108461ec43db87910f7e1eec5c28b570f020dbc1b3828904e2422c740902b15660c341c28b6d08062bf40ef81d9273549ee302917f0f621edc3c8927b055a43e4171927d84e2433293dd17f08461eec3d88755246e2e145c186d716f1364e30086092119242638695788e4b035c17444058f6e1ec43c88411083a174c2e78725055a24249d290350136268c171902b05ee516c20283e306261efc47d82731d0200f407994a292130ab416285cf0c0a3e2c87c82f713464c241a8945a8e4b1edc3d88791082210742e987bf0e4a42444848ba71c762e0417e8409081e28745ad8b0301ae530c11981ad05c60a8c10c83ed205604441a9827303ca3a0405b94a292130bfc93d906b211a10744848d932055429645b88d90d41364e139846b1d01242617190350b9e17ac3db8b85270200bc347875317061b5c2208865105a505c83c89092b52562424149099c6624245b647258f6e1ec43c8860524fa48dc80c834d0e4a2e9c71d8b5b06a250fa392c60505fe1a3c5bb84cb243d10768d9860520b91046a388411083a0a2c15882c721ae0b8c13a909a883b1a6c20e86090f620a2c82186330f6e1efc13a94ef203e2acc1718725212a517c5ad47258dee38ec1869012883b1a6c3d88b810c661edc33987bb0f221d545d38ba5083a108c71d877f081e2c0ca6182e304ea429220ec7cb083a1a6c145828d05fa364c8a88eb3143a1c943ba808511862a5c42c8227117551c6a388411298a0ab414594e705c64362a38c41128e2417482784231e2a2e02a38c6330f761ec430487550f6e1e44a6294e328e2539e13a828b214551c63db85d305c60fbc0da81b105160a3475e804128e1538e71d863b29c3)) (q (ReplayFast.packedGroup 6 0x1f341de82ff0c76255c5bd929124b208741e7958b15f9256e114962f26fa22d21bac685233a1e6c06b868f03de38ec5bb895b152e2e245c68b9f17024c7c1db940716ce13241ba536d8452048c9e1936c86eb05445c087d7076e08a48ce85b527fe512ca1488b516b601c4139811d0246210437683752c962c0aa03c7b70d0a2e345cf8b812c9e035c3478529288e588a5bbce3b0d0a46743cd80d70d1e07bca2f82ff12ae2dfc5bb8b79263e08a43e984cf2ab222d4420940716c20e940a8944b28524ffc0388273023a048c5ab837515fa1bb4b25c305046603d405b80c906d9501e11487b10f7614a45bd815327fe592c5ab4e3b8d0a593454b8b8d174a2e7c5c087d1077a08a471d8b6726fa22d42b8938c9c771a1454b81ef233a1e6c4ad931f17022e7c5c680d70f6e38eca03964f840a08cc5818fab16e2404e18c83ec9c771a1454b8b9f174a0ef40f7919d0f36256c98f8b81171a14dc34287b70f621eec0b394dd0d9613b435f83931736157486f90130f2238eab26c68f0f6e1ec4a2f82ff29c22dfc5bb8b79077a18ec11484cf2ab222d4475872f0d9e1b5c3c88b84ac971bb41e083110eaa0e3c235820701f94ffe1d893fe88eb054c23a94d90a0e50a2abbc2e3072514fe3ae81a70a7d2bfe44d95768f37092412387248e672bfc5468a93024e29ea397c7330f361cbab1fc70b0e61357e67d8d5ea06358fc81856478f92591ab24c3f90eb61b5c3c356478aee16b2b22c2290ae2143cb1656438ab20834290563f858658faa12c787284a073ab20c6dd145d58fe87a82ab210158f611980c6a93b52743c450478776411ab1dc40921bd58e6140826b1d2958d62078b00a4bb4974b1a56378c8a1a9ab1ad07f04d6430a92ec28104ea4092814c28d04e609fc81442afa4ba0abab19c589281d58c6aa3872ca637048498d562f8f9e16d2b16d3c30b5d07be34281eeac57059c1c94f9f84fe3e7a98dc41326354a3e042928eac5315e40558f7aac4f05542895625a87e51225acd62516b22c3ab12c12102462f5aaafc1230dae55225acc12516712bfe5ac8aff15f12d66090812316b14df60a8880f11d605ec1469238a5af4df42d94eada5ae4f2a668c28d04fe3344756908e883b1074aaf503d9efa1ca47c04ead86760d3c81e4e7f9cfe0ce4756562397122e7c5ca87d702a65886264944aac3f1f242b993caac3b137c289561b8af6103c86f561788e247eab0ac3a32471584e1869084ac2341a413f8ed4ac17582c14682811cf558360a88d54ab1702c4ac5560ba0fe09fc77455f58a464e429fac7d727ea218aadec7cf108b08a442255598fa616d2a84c7d30b5933466688f9ea61f4c3c37354e38b0a155aa26c40727792dae57d840f16d54fae93f8168a7cf0f8c10c53c18e1a0ea439853818fa642942da41ef8baa07ba9b4c57717214a3e06c93a8a497089c090840727d605e28fcc115043143c63868151251d42fe946817a9ffb492c7a78f45091e3d1a3c1c7830efe45f27e2c1b9036213e272ec17b251a1cb25bec167072120963db88018f621e52202d52b104903be40080ee83df07bc20295f503de46742028b7d170209f4140868f01ae2e2407c80fb010a086c119823b152e2c0c5cf85790fae13242d988bd10c24f9c2079509174d2df60f7919d080a035c13e827f05fe39740428a9101f608cc11d8afd16fa2dfa72ec0d701ea096c11b823316fe2a4457e8b7d8fa64f045bc41ef880a07bc15582c3057e09ac87082e32155235e0d09369295d10761268e5d1cda0cdc758417d82fa39a20f7c40504d60a0413e919d11ae07bc20e8b810d1e035c5be8b031f8a2e9c3db87b103e21e445ad8601080e45327e2c221047602a42e885cf0f6e1efc3e5840f084e217c40b92d10b0607440e9819d034208645cd855929a24cb45c6815d23f12df606b823b0ba61edc3df87b1016202dcac5825b156611ac850441d83de235c202828104fa46742e782ff0d1e2ddc7e2841d25a23ff42c28b7d08e2458220ed19d080a09f446b828103de0bfc3478b771f8a10748b848d791ae2e040f7840505021edc3d890bf03e21e443ca8b5b0c02162c5c690f11606049c2038fe2a17f467446b8b8101ae07bc11d840504d609f405487b70f7e2e9c85f8b030442103c45d885d10be210440b85830b8e07445b881f7033a0fb410c830506fa0dd45b351f982462a5a85fc8d70d1e2e248ce80d703de08ec202826b0502174c2e785cd0f7e02c405b958b25a23ff42c381db17360864af8847124d6556485f4ffd84762dd63d885ba91af0bfc3478b7703de101414085cf0f6e1ec446b938103e21e443ca92d129c618042c2858b16f243c45be8afd024e11c47fe48d7a33a101414081ef05fe1a3c5bb8fc5047609ac13e88d716ea2bf27e2c68f0b9e1a7412d92d108c611ac8fc84b124192dd617f8b7508062db412d8fc5218a430c3bf944c96eb096c23591a691af1f1c3478b7701ae174c2e787bf0ce602c405b958b25a2516c33484cb0d42235c42094ff16f649bc10c81db035e2dd20f7c405050209f40f795bd17022e7c11787d72a131edc3d887910f2a1b3c378855b174a54242d855bd85fe2dfc3478b77099e1f4c3db87b10f221e5436786f10ab656f4a7041ef880a09ac13e919d03de2e045cf868f17121f5c1178ba70ba6582c581840f0af6) (q (ReplayFast.packedGroup 6 0x6cca194b5585c60b5a4bcc979127d2c7e5aa83f9081e2c7a5aacb5507ee308a6c9d4fd2a2917063e78d930b814c664fe8a529aab35541eec1f707b937261168dc8a57f088c95f945291eb1b5c2b994a8894f4c64a6988f50956129c8e64dc981563722a7ed56d29f94c5698a8f4901ce3adab69c4711edd5b4695294dca17f054c85f94d8ad7b1024b5e54018b0250024fec9fd13fe100c51c56cf8cd21e22788cf1128a55b361fd83fd16595b2e8a1914f091e4512b64c03d01815b1e04d82d698fb160c2b6857f18f959ae2b2966a93fb0fe420789fcad8b133463356c38692402ab60c227043a27fab5fc8e929f958be116962ea1f73f2c87d833720855af61fe8c12ad7723843c256b989aa293ab52d6a5004d5ade2ac858e81df03bc2d956758f6e59d40f88680ad6b04340a155df8f9e577ab59d55b028557b608c84f88f1f16143c754bba97657b452883b513d957b61d683af13ed52ee5178a25077627aa511ca232bda2942511d4bb075e0e8c51154bba97628bab58c13d26655abe09e836ead5b171ca3fd47f2d414d9e186936707d92bce38683a315e55aae10285ba83a7205c0e94a338e1628caa9cc00d2a7157f635b95fcad5304e40f256438f6e1eecb2156a7a2e63f3c1a6914691af103c46b492dacee0e8c4964979933e0e844bc549d8af65272b52c7bf022247e2b36c7b70f6259b2b51d17f1e9a12a48ad56a18fa2109ab4fcb271822100c626569d821e0512b4dc62708b55a665859510ad2f46a434d91a6ad2b5a5434f869b1dd55a56774869d1df55a4e06c923e961f2c3c5e18c1307f62ca2b48c7cf0fa23122b47c4cb16612bfe57f94fa95e71f44579568d845e088c1148a7ead1708cc05d80f4abc357845e15241840e4902b44c0d502c601bab43c33321fd5a166288b290806304ab41d1511f960cec87d567b9fee40242478feaaceb1bbc864567387e6101c2048b20acbf081cb2f566f958e0874593565d8d3a453aac9d59309aa132c61441cb8442101cb37947f03952c3eb2e8b0f07ee2edab2ec40707e62c72b16c65908fd57c604c809704310bde17b96729c77026471d42f796ee0bdaaeec46d0a56116aabbd5ff08d9553e2ba90dea9372a140938aa2a82f0814a4d53f3861a42149b3c20d071d49964cc84c91315436600e8144a1af081cb2e502d877659a2788d2650f113ab62ba962c9bef166c81685629b9315e49f948a18af63ab46e442f786ea1a1445082f721b122863429673114237dc11d80d705ee1a341ba825b282203ec78895dd0102031c04c943f013657c486b4d1b802e037ca2448ef824615fc68d48a186ea0bdc6fb967305e61a14344868f0f6e19cc6278c510f8a30ac2d0823b01ae30d429180fb2bba1b5c61f92d10e16536447788e91142544ca7d8c1309ba505c9b34df785ee37dc342837505e63122aa3d5470e61512e265847124014a0e26591a8a4b7011c9414df78d0a0dd417b8df721b30bcc5644df78d0a0dd478882f72ce659d4342868f06ea07bc3db87bf0f6237dc92d808125825774064944b1566436492e544b83de0dd43428081019201c43e7868f0f760c4486c944b2062053cabb50d98b56553a86bd0d7058e0ab486c50d7a1ae0ac48a756798d7e043c1b6525bace61a140f792c124b60f3c07c92e31abd496e1ba82f70d0a07bc9608df72ce659d42d5868f2a9e07bc342831106ea1edc3d8925b25c659ecb3c82c7057e3a04b40c28d211959e68238c510cde53e292dc0d70f7603d4103839305c63cae92d8f2a9bef0bdc2d586850d1e0dd40f7968100e24fecaee83d11bee553e17995929bef1f3c2d58df72cf2553c092904718695a0634281ef25820f4412c8d5eacff15e448642f785ee0dd291cc63324714dfe9b681f726fd493618a924cacfb1bbc366567b8dde1e42b3cc375058e0afc827537f82464dfab29c5752ca559de49883a912d5577eb17870b2bbd59d6342837503de59cc3cd931f05ee0bcc4ce56738d0a4672948c5370f76059c94894dd086a4c7c123824b07254a46344868d0f7610e4948931f048e0e4aa5bc407296d59c6747827f204959be1108407084d20461df8810ac7715ccb1d566d8b161e52b35c5a11b321d74b285607843a581c21356698246089c20785811176581e42e885f101e205cb03566782a21c34b185665875a28baab3d5670831598ea5c838ea9230c54a485661a5c6032402080f8acbf084c07e565d842603eaa12c58128494c0e0cf83fb2605596e0919630828701140a15659835a0c341f65657848e092c1c65655a6de1cbab29c21d279622d4459880f25aa581eb038176aca3229c4694b178d162c5ab27c31507d95936581840f174d592e3e286d70e594ba68cf92e92321588e3df958ba4fe0512a03c3ad280d4b6e93592daa80f089ca03554d824a1b6cb18544786be1e42a03c121080e55329ffc04502892a4e549857315354f0e3db87b10f214a4612584390d9617a24aec95d12be17a271dc1db018d3346188838e883b334420e437586ea1a148ce8b7781ae5062408c311271d0dd6342919d0f620dd411d8b77152e2e0411383b70a5e148c2dd825b174a2e345ca80710fa2054c385817b101a204444d88ef0a26536426f86d7173616145d34b778d0a46741ba823b0f36035c34681ef28be14bc291825b01f6192ca7080710102) (ReplayFast.packedGroup 6 0x1b644e089e50db625a236cd641137e1b644b2572fa02a3fcc2468ffeae5b037c13456418dae5902b95d2792e4611fa361c6c70d861f02b91c0db05d95c8606d82a6ae3b189413457158d7a1aec3e057038c121c02b80c7590ace1e12b78c13902824e52b76cc9507f2307238ac7150e2617a2b6bc6432dad095e0258256adaf191c96956c188a25302b4fc5fb0c3a1adc562524b875a492ab48c62b0f8148b627e8509245959b6a878027272a0184177529590b24e0ca9e50a184d609f4850508782b6066a42ed2950251216684391ea87bb197423d437790ba2164420884707ba0ddab19c4610989588e320864525a55836a0884d514dd55b63798796985f1edc3d686a89817056c1e848dd8256340a099c7df0d5504b60998003025922165eb8bbd060628a20fcc4710cf21f1c334856b0eb21a8446e8857110a15040fc84b8955f0edc1cf8aae96472c8c6058403185d2d4e1fc8b52a95352a4b4f55698a1e510aa71c271051642a22fec2710516430a2b7c5fd0add37be2fa8dee9bd300c46f44f338aba3ccaa48c5ff2dd941b60f1906ca88f0894b60539b8f9a5a42989c35726254c063b194e299a31c6c66852c987525832948c76f2921204638d8810a49b1da49264b7d8ec658ca278c72116f905860b084f0910f16844435157848655a27b0c3b707722b727a3c4a309123d1a7a2d2c92e42126c25184891ec123be4778b5596aa126c2518f4496ab3d24254915491df45c48ae849d1e9d18a68ab8b552ada02143dd86292522236c1c6944711de0bda948d15708ce2d549488ffd086e5bc2948cb5522ae0204ab6862905ee23bc04282d327754976244915291df1ec43db87950c52455c23586a708c6119c5aa956d010201ec04282d705be026c07880f30176588c1b296a5087210dcb6b96930a46161492e4629a2ae11ac3538b552ada02143db87bf0f621eec1238ab30c524fcc34493c30dee1bbc94885e9047659b49f78021004a239c9808585015206ec92c939b137a24f44ce898512a2053c1fb88eeaadb11acab64b558d0a2d52b6cc46b0d4d2d563478b54a0570bccac94b55a2ae0214412971520561edc3d887bb08ce11acb8e87910de60f3c5aa97012e06081c10981670b0a5b6492ed72505520c9cb78972324ba126c244869d2e52471ab91d723242a475c840971f20115c8eb91848520f20a0490657299396274c26f89bcae4f0a048d957258cb211eab8ed71d0a5e0bda15ad08d056a3e2ab91d0b720d609bc8f45721ae42122c24e91ccae433dac2428f74a5231bcc3db87bf0f624a44559571d8f6e1ec4b8e86f30f215c7e2829442ae3b1edc3d89157010a0f3c9488790a8a7514c98f5717ae2e564ab11c03f2c455c6e2838f64a10f48b4282901a9f373e6c8438fa29f37140c2878f9aae3300e401d8f98a74717ec01c850f27461ba2b8bc2ff135a13244ed52918dee1bbc94857158f6e1ec41b08790ae270ee457857018f6e1ec43dd97010f215c4611d92f2ae1f137c7fc5701ae020f3ab86cbf3074a2b1ab85cbf5074a2b22b81c3552e055c2632d82daae0f0c349bb50a58fa642942d95705a9ba14dab81c3cf2c5614dab80c3550725581e0919606adbf181496054478f6e1ec41ac8790a0571edc3d894469d5b088c0918eac9d2f3a5c866908d04da3bea74bd02b1d0209bc74b502b850e40aa580cb012dbd5bfea7e8b80adf30f5441156b78a1213f4779515781f21a148ab5639a2ae0bdcac2c6490d4d455e0f891572b0a4b9439255858f621edc9e186f305ee1e5405d81f10dde56128abd3c30de60bdc05c81f127324b045aa92e522ad5616b7c8439086e5ada814d0292c725612a21d5870bfe00eca2156f3ade60f3a815d02b04f64232b7ecfcd1fb2140c7e856fb87720e9c5b04bf7820a14145fb56f985ae092498f56f786de5b541b356f586de5bce1bd836cade31e6c6b55157a2ae11b2b77d2cf090a126c77056ed8bee17c484656eb8be617e42ff91e8a1831214860567da102123c8395177805e4c728abc68f0c52091c3db87bb086a4bac933931f0a2e0c44b3e4ea99d52143c28291769d53457c28391569ccf1ad435b8ea89cc75bac7318e670a0639b2b75d6eb0a1e141477956eb9db2141c76850878a0a421aa44c5210a6d41b6022969ca0cb1ad43735021a0423b1c73a826f1d114086832905b04f64082832c26d050e42a27cbd0651f2e141c83650f98d0e4b1cb495025a91243e413d8287204943e683f826d21850ad615a90f8ad4b092cb5256e98072143c98e56e78d6a1b82af6c6cb2bd95b9601b8e62adc717dc97856dfadbe2c9a85dc05900ae42eaad5d5ab05863dfc16095aaad6f096ca0b96b6acdf1bdc30654d3a9a659bab70c7b70f621e440f886ef162d5b7e60883ff16fd5b767a7848b22cd5a360919548acdf5a34b3756db9efe46a415c90f4adb31efcb3bd4d109e953f6a7e8b0307ea2c724bcc92d12f1403680685031fdd24b649683bb2ced5b5e29b96430b1d5b56086814496df0874a414b0196de2c6c1fa8b00aadb1ec43dd95158de61d52a7ec40b07ee2dc25b7c40b07ee2dbaa69d68d044e088454254a9a9520fe42078b1aa953307c1fb8b50a8a70a6418a9376a8670a6416b5355821e1b326b5c7b70f621e440f886ef263d213e6b5884f28a5321e14c94c2969f2d3c9aa8c869847))))) (q (q (q (ReplayFast.packedGroup 6 0x5304446c45d08c611846698ddb1c4200bc445c5fb2e9111be0bb8063034616842ce85990b3e166c62e8c8919c616e42978531191a2b8436b86db191e2f6ca088b3f024611bc64584d914d2036431484c508c61184b888d2924fe4ffa237c1770b3e16742d08c5d0d06166c64485b70d5105de0d1817708de11ec24080a10b3a166c291852908a24d0c63c858f0b1a32742628c9b0db61364b06862917bd21de3dd84bb0a4121ce1d492a1180d11be29181a308de150c439850309363892439c06308de126c71a846f0936150c712846f0346127424d97431132202c68288730b2e06f40f18dc11a5600e41a6929a90e75d0c44888df0bf6150c3b98d6320ca0c9c2fd97490a5611ac0178039028e32c240ac49d1a09136e00790d888df05dcb60805308fe003c22292d119de128c6f0417788de150c23b81770a4616842cd8c5882ef136c251855b0a4614a40d185a103fa07d4100859b18d21b5c6358d63166214ac56881232906205440781770da70eec61444db80c6068c71a8e2508ca37842fd9749005e11ac66a446f88de018c71a84651bc2068c291859d0b3631e42c7849d0a1e34140f18d2a88df018c029846f09b648f423284a31a01136e291859d0b3616342c7849b094619b426c960d19de02ec5cc446f8cba16742cd8523193643242c6406383461664319846f0d32126c03186d310e612242518dcd19de027443a8dd509b621dc28e888b0cba19643e085b708a216842cc859b18ce14a44768c5914e61b5c635488b8a3e02742cc92d1258e12f42a5821903c20304b9f804719860a1c69c48779b9a027443a8dd510ee4b4496384bb0b3e166c4458c71192204cc35186d70fb63252445c59f0b7216dc2c393e90d46345c2838c7290ef16842cf859b0bae196443b847708b6317c2c3953890ef16742cf859b19125d5c64548758a2e150c6ad85df09e5136e24d869909b6078caa88d1711be141cba744db81ca16842cd88751126222c26d48758d6a027421a859d0b3e5d0c275850701fe041c68b923b1afe01141258357028a009c03f8d3900da330c1368d5c90e7117403146d380c61174237849b1bb2127c237406388de126c031975508de018c029863d893e128c9cc804919f9018e237849b00a6018c6e384a31959018e23786990912068c24d85ef00a616842cd842d0c2a112443b88750fd21fb446a8873111a232426d863d094603940318cad1baa3734677809d2ea5018e2f78cad1b9a33bc2a195372bda018c3268d7f0da6090c4604cadaa3e48f4aff8cac9a97012404e80c099c716742cf8c6e995b32b41438ce2996b1284682446f88de223eaff888e88df378424e8de1034617bc23785032e925d0c017889319aa1fb422484631be511be23784851c0d11be24c846f1c4a38bcba285430bbe4d14ba58d2a911318cc35548338d0a1f02029c0530c1620cc4448d4a826716842cf859b18be315c341813291131a642d0859b08ce0a0465a80ed1112136a6a5c60b111f223c6a64d3d80320512447c467050e3352444c8890fd2112422e8d3c9067014c30188331a02180c2518e349067014c30586031a9638d42e781a3106606f424f84891c56380ca9b81e31c4234a46de877f0add20ce02980490c16180c6a58e350b9e068c2d0859d0b3e166c34e82c31066030407284db1112223c448882b115a34a424f84891c56380ca9b92d11c424a3c35a84eb01fe0512419c09d0912380a029c5cf034616842cd80532ea23784251848919de373404e953725a24b1c6ea854b1bca226444988911016222c46f88331bb6181469c8e390d3a136a419c1a300a65d446f084a319de173c2448dcd2a6e375404e92d1258e152c6f2889111be5544449888b0b42166c31986990c1a136c0238832aea75544ba180c10a0e5d4a71cc0e50b9e0274a9b8dd52aa2030401e8e3900ea330ababc5b70d455d5624f8dd8aea7011468b575180a63764ba0c49f1bc1014e0299740ae9f2244ba1574d893638baba0c49b093238ba029c49d2e82068c2ea85d30b9e17ac2cc974d2e9e140cba49743005200bc01c88930fda112424d84851a5637cc66a8e0703c6014c04e92d1004e0424b9f574f8ab6173c24d84852e895d3624d8d04a7d301142cc80c12ab6025c04c93e902895d2e2878062ae8f150c2428e02ae835d040d140638b3a167c2cd8c6f0a4631e2029c5a10b3e014c0319746ae93140cba45747889637caba0d7410a12140c24d849d090a5d1aba0c5eb093a126424d84852e825d1cba4c44127ba5d0aba3c5cf2e8b38bc6828e072a6e3892ba1c59d0b3e1ad4271574180765d043028d4cae83126c71a573f807a4b1c25e809d0a96086407980c0aaa3078c68b8def1b5938e601480451a2e141c1a795509bcb1ad42ea85d30b3a167c27580ff020a345c02281e3004e03040a28159031a32e26a8c09d004d068e6a881a31bc93546232846719b638e4aff82871aa111262d0859f08915cf69ee859d0b3e04142724e3d80b2112a0d1c49b1c79024e4168093052e068c3f343098d720c22b9dc04f0c16097ab9cc7d30b655cde3bf85f50ce14fd611793f4ae6b1bac3788b16ae671c5c3e0573184c20bba6eec22500ea3772acfc0a72b3d5c863f186830b7608242625575802255d257ccaf9141a02bc4fd4af9815602b457c49698d0a4a24b9082ea8db3) (ReplayFast.packedGroup 6 0x16642cf8ac3192e2ba448f89d9024611e42a18d7f1a7232642dc80d92b152b0e02986070e461bf436787a503fa07d43cf859f123e150c2a58549117640b40918b5d1932100c1ad83ed181d22ee3d281fd03ea1e7c2cf8ac315ca103c33488bb2849271e09988792d8216742cf8c8f187640b42988ae091832efc029487982661c8cb6080530b3a167c2cd8c89118221e44e38b4114d62f7637c8bbf8c0e319a535c6bd0d7e34c24e3c59f0b3632542cc8581138e1a0cb8a8dbd0df1271e2cf859b192a301c6484879ad82167c2cd88c1192a271c4e4859d191204cc39180530b322efc303860125fe32442cb9599123e136433484790a8629ac69c80d910f11dbe0dc8cd309ee1dba5dfc053118204cc39186f90d7e1af42ad859d0b36167cb608c890b32165cacc9597177e4f249cc8043111a29ac26c8c910d065c525dfc59d0b36167cb608c8900a61afc35e959708f21aec4608c95138e272409987230b32347434184bf192213643348a6b1a7221e611988790a6d23062ce859b0b3e5b0464480530b321d8c62b8589177e247c5ee9277098203644609715265a0044aad93991e892f762cf859b0b3a322448f85891682014c3b189c713922c5cb7086bf17ba156409381b3193248ec9e38f44977f167c2cd96c10b3a32240298c570b122d045df86070c121804b378bdd024e32640a392ff192213649478a6a977f16742cd859f2d82322402981330e46315c2a5858916821d8c5df8c99278e52e41f68c1d196a2f741fd8dad0936370265ac59d0b36167c64484770ec6271c4e480530dde5b8465a85e8977f16742cd859f2d82322423b805318ae16245a08763138e2724091812715c62f7437796e10bd232d49e48bbf192219043514cb58b3a166c2cf8c890b32340430f862b0d46131464880d919f932660298d2b0946126c66f95351a2d315e2ce859b0b3e32243b18794988332d47174ae783721dbe3b783ec82672b9c2cd96c10b3e04cc571853518ad2efe2cf859b09b24bd453548bb9c4a14146f04133ad822b9c62b859d0b36167c6448053177e2d0445d8bdd024a04cc64a8d632a863102099c59f15ce166cb60805318ae22ec5ee8133081230f2099c7730b3e2b9c2cd96c100a6315c45d81330e022d143418c910cd23702099c0530b3e166c300813319221a746e04b458b325c5245dc59f0b36271c4e486cf0f4a07d43cf86f50de61bb464a8b17187a2d145c9890110c20edc45d4b938afa1e1a5a2c59f0b3632544e389c90b3a3224b76840d17262d14ad44bbf8b3e166c5df8c3c9883167c2cd89c71392167464485990ec65cd4b9987c118061ce41cd8d10977f048c0de816b0b3e166c4e389c90b3a32243d2859903fa07d43cf8bbf192a1d8cb9a86f317ba051c1d68d110e721f02573d6c115ce014a5dfc6cf16ba104c2078403082a26545df8993181e2dec37a86ed2b522c5c5a2c2a10e2a4ad2573c5310b3a167c2978c8d15ce360c5a2857f024631042c285bb1a4a0814aa192849883167c5a28ae70d9e1e940fe81f50f3e32645ae840f1881371e2078b5c9b7b18043514d7f9a72378406088148a9b084c2cc87c108a214842a684c0911f223c71a4d5d840e0792694c5d50bca1be2633cd2918cd353623c843724de009c27788769a0316646948d009a7338946f08505093a34ac0228d0496bb16045ae94009a531264ba04d1d8b3234063e0854918cd1a2e30086f888b31a2c22c84c4998707640a249d989361a646ed491f80a6181c48f8e07090a378248fc48909363732464c1b3004d230610784bd0ab1223611992f282ef114c34584c480a716842ce859b02ee232402984c318c9068e260923f0f76018e109852080a705dc03181a31182014c44684c1247e1edc107855880a723040bb8cc3098205dc4608cc32d2610e446480530b361a0c68084ed162e276426c891e9a03167c2cd8d011921330e66180630346118422e8ddb0a125d1c7154d018b3e166cb498cfd89b229aa67ac7630ab12c46260923f0f6e2c4266ac5510aa61edc9ef48c1998623240d185a10b3e166c62f88c118d61b5c2948c6899a706e4a1b48c19192018c0bb8cc30b3616845be8b310b3e317c295859f0b36168462f8ad1024614a463486d31181330e464817700a6330c2d0859d0b3631644dc8c791376114464d964309da2c5a661c8c91963167c2cd8c70919314bc2918063034616742cf8531119232346718ae10dae323ca088b3f024623041dd8c3a995b1f7465848c982ee23246568cc31b9a12646ff4cc3890a121c6ec4cad82ee018c0298cd2919314c4291817700c6014c0d188c9195a330c669d23d08ca34042458e02998705dc6e684891bc123260d188c902ee167c669845d1985334e26096930d06298426c8c729987018c0d18461111a5d1c6ed4cb18b0a5aac9804cad8932140c24e84850a1e37fc67a8d1d20da37f264dc4c124ee145c22c820f0ece1562630d64309811d9e3b3876b0bd105de0bb8063193638ac6308c9b00c6014c65693c91a0132b60bb8063193612847154c9b9936126424f84651bc1326e232817718cf5d346ec4c618932376a603c6691c5d2e662cf859b0b4214bc62f48c18f5207d4100879f2a8d11be06c84c482ef05dc0d1846f118223262d0859f0b36317c297858518aa318436b8c629183068c031846f0a86)) (q (ReplayFast.packedGroup 6 0x360c0d78a6b0f5a155c37c85cf25a235c20fac5990266014c0fa87dd0ec616ec102855518ce1afc30393990022148c99641f58266018c02986cf0f4a16840fe81f50f3e167c25f463d8266018c2928b988b3304cc03180530d9e1e942d081fd03ea1e7c2cf85870b0a12fe291853118c62cbc62a8acf1b8e309a100c585250904ce2cd85a100c604cc598820100a506de0db88c888b300f46a842018b3e166c2d08c5f0d9e1ea40fa82010f3e14a42958c5918d22b4409186d32c6104ce2cc85a10b36018c2ce8c65097e1624635855b08b2167c62f80530d9e1ea43d2879f0a5214ac37c8c6916262b442ef86bd0d7e565c96881330f0a23f4475872d072a0ea49508bfc8267128c099459980c616842ce859b18ca12fc2c484590b3e317c0299399001e14a437c85df0d7a1afc23f9596897f319c22c923d00a6319c9e381ea88b3247c02986070b9e018c968845900a6181c45d44599a0a04ce24d8cee80c7014c099874308b2018c3ed86f90c021a9a031c05302661d0c25f80630f1a1f920aec15d0a6d018e633813300c64f940298607279218f462044bf88b204cc02987e10fba16dc5ee406380c6166425f85231585018e09984bf0b3216742cd859f19120e543d887af08a214ac0318aeb2bda21ca2ccc4bf02661ec402986cf0f5216740fa82010f3e167c2cd85991912114429584c515d6036472e80ed14dd166625f859f02661f8c2ce852319161a743ee872300a61b3c2cc86fd06aa369225fc133097e16742cf859b19121f8464644bf8a4604cc029859d0b361d0c64e445982661ec43d780530d9e1b0435f8459097e1f843ee815d0b331ebc3d4859d03ea1e7c2cf8c8f187632342cc957d0b3e167461d839513260e8c9c78c008b3316742cf840f07f22cfc9278c1a897f166c22c859d02661ebc3d880530d7e167c0ae8c8888b304cc3d687b100a61afc22c8555041e29a222cc13300a61e343d281f50f3e167c2cd8459097e165c2cc87430fc9166664a8c710d9e1f7c64986fd187a4934b768b9312022184b5083bb07462b8c4088c02897f16dc09944598266014c35f87b10f5e0576228806380c61312099c05310f2116435f813308a2068a099c815026616742cd8c7908f2014c22c86bf0bca178c2cc8879102a04cc36781f50f3e166c5a28683097612fc43b8c7f29ba0584103816502ba49bc26c8bff15b2298c2948081190203dc1d492dd286a599c2cb8b372c7215360908bd488b321e440a81330b36223c46089b913662c5c64d84770bd21c742a684589367166c40a813300a626e444788790c0e180497f8c7f123e136453180d908a211b4262807b01023532460c439086e10d4630488f902a04cc2ce859b18f116662ce88150b3616640998c788b3321e42cc8cd50a2e2c422ccc8790b32083c25f854d0f6a14642aa459990f216643db8451098916662cc805310f2223c22c8477086e23045df85e891832054099859b1371223e35f8555041a21dcb8a4879902a04cc65848158a4620542ad813300a61b3c3d487a50b3a1e7c2cf8c6f0b0a31dc43c8c730cd21e1447e85310a5e23ac56b8c750e5a0eec618487980a61a0c2cf81330a46167463788150b0a1664b8a86831b7a14bc37c48158a4604cc67193ef026620542cf8a60902b16ec102948f0266082402985990b3e13644d98c730d065c846de9715282a49da099c0530b3a167cb608879102a50440998b3f0b0a4fbc50184d916861a0c6de888e82675b04099887900a61b3c46087b7138616ec10282391506523c2aa86bf265a008c5df8b1695071ea42ce81f504021e7c2cf89932cb62b824e1c8c110f22054a0896c10b3a167c2c289c513865b845ed81270a62051c64c48c1902a21e409996c111822a0c2c28ac38a62264a541c8790b760824534c4c508ba319a4c9c59d0b3e30ec1dd8ae09183205443c888f28ca205402986090c02181cb37887902665b043d4859d03ea08043cf859f17b614c4aa68ae0911f205443c96c100a616742cc859f111e30ec4ca89930b0a32b4acd84770b761aec2f482090c561312447c05310f2166444785bb041249dc26284532e2a4d3c553488f902a21e4b60859d0b3e161494582ff191520562cf88152d8221e42ce8c8f1b062d1c09980530d9e1ea40fa82010f3e14c457481232c620eec621481580a604cc39188150df21aec35f86bd0d5e2c4c37e832710f25b0436787a90f4a16743cf859f1182360c447857d14d21a0c5a186690f0a38946c688fd020e14c447584eb15061cb444c83a9107a0c22534c5990f812766b2489c7874623f4475964a911f014c0998723102a1be435d86bd0b32223c3e048bb894612746f0488f90f22304341881500a604cc39186f90d7e1bf4b6086cf0f4a07f40fa879f0b3e14c4447902d16ba100c9488c0e911f014c367859f15ca22ec3348465111d230602981330e46205437c85df10f25b042ce859f11824e640078049008611742409711098229a434184d919152306b60805302661c8c40a86f90d761af42ef859911821a0c3e048c18b3a167c64586691bc212742428d05258e381a40ac8792d82014c2ce859f0b9e181c30092ff1182360c6478c8b0cd2247c6f092c710292306029860125fe5b042cf88c1168e2d0c334869f1c69230643c853110f2271c46080530c024bfc30381332d82) (q (ReplayFast.packedGroup 6 0x24d4a4789b71382158410d898113220fe45f646d981c648fa10dc21b132114ee182830d259225ba10dd48f136e27042b0830712ca14cc49a81f5043514ce118813d03cd086e48d948f136e086c1db8533023a079c10494570042005406141f5938207d44ac840d0cde46ba299c5611c0a26d421a8437087214cc268853a8a6710d421c85611c0a26d4a6e896f02a208bc3e4942884370c1c4b2948f136e494c0f581e9023a04f41198235126a264448d89bb0436260429986d913821584206895910b60e541dd83a1137e25bc431c30d1201216e21a84391c0a26d429087b5190d1b66842876506b61e4c3ed8681860626f2299c965291e26dc2f18433086e14cc4e09613210a25bc93183a1228645142488f428a6710cc21b8680843707a411a89bb291e26dc2198437043614cc4e086818ac23d648c68491233514ce10d81e9046a26ec4c8830712ca07ac09e8935291e26dc29987968a77068c4d24533886e10e43798361137e0eec86f91490a76451210dc1e9046a26ec4c887d7060e25940f5813d126a086c08e843508720fe44e0879707371b3c37989bf0776599caa4839792de53744da4307860e27041cb840913210e5e2f183270ba60c1c3808025002a0e5c4dd823503ce052429986d924910e5e18389c1291e26dc21984370ac20dde63d91ae860f0c9c2f185d3060e1bfc3cb4307864e523c4db85e3004a0054340896f064252f44c0875d060e0ddc49a81490736079c11a899113760fcc431885b25710dde183852d132214cc4da839707e626ec388837710c51a063ec83270bc6009434083231b931d943ca46819322009400a93390292079c11982fd123518fe2e685d90c7e1a026e3c1a90272079a6ded267284d36b611894c693f32bf417e89f89b4b103c5844bbb961259cc5dd4d8398660bf453144e9a7ba13a247ac3f911e935fe8b99083067a46aa6aacd5506962e4a6aacd551f460cd47c84d5586660d348204d5188063c426a6c6c309f134e618683d09a57402c282921698d70fe43c4457b8af6088c9eb4c6798ce57946354d2582a20ea4a6d4d17a33a0bdc62b4d119a22345a68ec30105fe27b268bcbc305fa28b2688c2ff06022892682ca7905fa3142680c2ff148d33fe17e8c4899fb0e149f34cef96b22a1c0938aa4990b2ce461a8c7f2c363212671c36107a1337e3d686cc96a751bc119821901f602c49364b1dad0a2d4c58e840f18412d4e1fb8b5299ab32d4835848520f132d624d848920c13276a13962d193932c62479160993b49e41754c91853a0b5a5d7cbaf19220e841cd8bc2993748ac24d9212993327d417e8ac8992f5baca48906b0bda41a264ac6eb0de217a2649cbe309ae28b234fcc930d3e54fa649d1d50d3a47a2648caa5072e2b22646cc8d06020bfc5284c8d94ee0bf46274a65991a2992647d42724f1323617e8c349917104c60b4c89a4865a5a5d7cbaf15620eb45fa4c818552030a63bc4a31e4529be5378f8b14de31dc7be4c75893631d263bca6f09363da263ac4892395308e6118592985313346144c078bbe301a48ac99b06022452639cd49018531be589836481a70364069847e98d7319c80f8275209931a63ed86aa98cf0a048504c6584ea427a631cd49018d318605a84da98bf5b1c16f41bf837e0404098400787aa001c14b4c5d9a9259b262bc0d705dd07e626581f898830e9c5d54c3b8fb64eba613c15b2b9d04b69d9812c983b1c84b154c1b8a8657b2607c45108dd301e14e932097b72f6c25484a32221300e30480c8980319742a4848097ff567c553847c97fb15241ee4bdd84d201941764bdb97b657fc2518bdd050e40ea5eec46522612f6e25184671d4d2efe2a184f897330ce41a5834f1f792e4e5c983370692442a5c9cfe706623f225aed1b10a1e46320e8c19f080607425a3d6d125412d162e785df0e012d0e17f830114a52c2658496732d9a2c625a0c5432a352cfe2ef84f89157169ca3348838fc61aa22a0c6c5064907c60f8945283e711c43ae81a71b32150445581f3110612e2598c3d125412076210815110392b465988aef09962b42598c4c92b892cbe2af84710a812c4638d839107260c441e845418b6652042a04aeb84ee09ec3984ae98ed2593a572c4d71b912b8e3e396ce95c317342ec8700873b0ff41ce4ad79d525bf2541ca831f1e3db424d8f80959f57b4a6e4ac38942127c7b54309820e0c22541ca83093a12a49114a83a3da128c8ec4a6f94de1274254921e94df47a425191d494d31ed41f64a61a7d60862447c49b111d280e2fb85f10bf648da4f9c49d095242024e1c3b92bb526e657a83b7189d26ce2eb85cf0c95264e2ee85d50c9520ce3f18832923f057c8fc89018e2e0e3a464c30f071523063db83ec917751bc0f246818d021a92447c43b1206127424c8f8890f349fc01f8d590292076494f4877844e08ac4f9487380964bb2430ce1310c257a467f84a31c6121867008e310912384a41fc7bf042e5cc240ac24101161f9a3d4c4d5170d1e9626a97388f3f041428386d38d6a13a20d9c1b302350e761ce83070e1a1d6cb5f883f108e355231ec1af046a161c0f345998ace23e225fc8a7113907f634687c083eb08cc05d81e88267391472b83391c81018e11193f880a7168402980630b3a04cc2cf852318b9014e2cc863d0266018c02981f52822) (ReplayFast.packedGroup 6 0x10e4385870d0f39258e9c6801a92af2714a6e8972928f5aec45948d7881e006a3eac2210faa235a498c0d9098d23962678679214922be1fc801a90ff11c4457484f8bf61adc184883d11ca5552409c71707191f1e1e093648f4b0f541859273261919b60d683e889d7167c2ce84ea847f08fc2fc865329ee09422bdcda5177514ee31493fc89a31ed43c844b992f653744e7424f886a10dcb494227886e10e467a40ad886a10dc113401b8736093c25c898b128e26842d0866d133a19e43e3801b015a25f43ad85830cd22b8c26588f70af6544c4cc887f0a7502b600d84b9049e2684336899d0736262c4a384370872334ca028996803702b412784b909a2258c4d0894701ae100c20a897d12ae50b414c82e90f6e0fac186801a8cdb12e4056824f1342251c3368403082a25f49f189568cdb093c05684b9128e524c4cc822327ee0a444d08437087219b4427897d19a64f8c4cb89570eb2504a336d49307364992268c24f0972251c21c84370cda334c4cb81a113421d643d289990f92104c11184d113211e96a49824f097210e421b866d19a6265c4a389a108260e6c4c59405133919b612784b9128e2684209866d097226841cd898b2926267433492828cdb093c25c897d1342251c1cd899924ca204a25cc24f128e0e6c4c58025002a10dc21c84b90cd6265c23889910a62148c4988145132a048cb87466b8b0a12da25cc24f004210cc00a84370972031c7a244b993320e6c4c584c9049e251c2bc80ad097225f40cf8223086610dc21c947b1e8a267405486790fa61e940f988b3132e4b543b185591322505ca418085126112e62e98015285a50cc314825c849f02b4a0e839b1316255c12789a1272619bc5f6424f815a035c25c843716fa265c33589570736262c11980210bc211c4336938b27ee0a9c9c99659297a258c67e824f1a8119b61cd898b12ae19b44ce466b815a19ac00d938a8cd7255c1cd898b133a19ac336c66d086e2df45cc466b933a26841cd898b12ae19ac21b8439172610044be8cd31733512c4cb4b93815a0e6c4c580210bc210dc21c919f17320a9c9fe87b72b2e2e4a5ccc39b131610dc21c8b9897db255c01085e1086e10e4656905d233e0aac5f690e0995b10dc21c82bf080241e45cc897c97db0a9c5ccccd3172711c44cb49b597322e4a49dc38304d124be49d8cd3125d267e4ba94dd139125ae21984371e8925963e785ac926b24d44ee87d313c124d63e687cf13b5245e21b89b113ae54044ef4901891e47f23cec94329ba2532269c7cd0c76377225cc0210bc21edc3b282a705d912de21b84392b450bee26b84cd135502b6056899929260bea056c9170736262c26685e30ba610cc21a8437087208b4269855b015a265c669897d09721e744d087c90eb616cc45988e1120212dc49a899f13221be436b8785091e470a49ac2fb0c92220417d490189a6156c48b839b13161334116879d13421f242d988b1087210dc056899719a625f417d85a12a2621fcac2899e91031f7c9d7487f886a10e4386870b12d653744ca479da8f60bea25cc4d30ab6245c116839b13161334066887f0f3a12e4440945c90ff245c1cd898b099a134c2ad80cd045a21f4056899705f616cc45888b311024b5425c87a710fe51ec4d0487f887210dc669897d0ab607444a3959713221eb49d786330c92537c4cf487d886610dc0548f449003140c8fd47c390fa21fc44088b7273e12e2056c39b131611c4269855b122e08b426682fb086e20043e185b3116224044ab80ad1eea0b1c7a947c38f861f3c9d78649133d24061cd898b114a36644be885b85320b6a400c917045a0e6c4c584cd05f6008400a80c30182200495844d38736134c4c548018abe0e6c4c587c30f5a16cc64388b103aa25f2269c917099a008400a84372a02265c10d8947018258a2268c1270dba509217dc99d122e0bec4ab839b131619e426980cd086610d421b84d1133208b43e987f51002268433485771e8a4294054863328f203ba400c39b131610e46b194b5132e25f42af81f28feb00842198015086e1a060608f4489a3245c4c5899d09a61a0448b898b133a134c4d08669004210cc00a84371e8a48048eb80c108e2123426889968d03245c0108015086e504465689470182265c05596d28ac3161c10d453b8a5e267a268c58724350e6e3478435086e13021bbc20d040e079a183c64908d9089e34184c0843706bca4741f58afa15944eb40cb9296032c0a7c433086e129a065c0cb035e26dc0d68981041e06742198437029e26ec4c881f5123602ec4ac855f07ea0dda0fac7d7045e1d740fa89a509a22cba0fac435086e48fa0a7c14f2a1602ec4de895905f226420a7c91b05fa2642065c991291e26dc06589bb029e27042b581f512365144340414f860e25942998935019626ec11a81e7023a053c3cb8227086a10e41cd414f860e25943e8956d137d032e18389650a6624d410d80cb1302584c842896f13220edc3cb87d70d9e1bcc4df90530a75032e4c8948f136e157c3eb948f136e1d740d3841f060e25942998935043608a42b0859d029e4f2c45888a50fea508440080ca8ac310d421c815102a60e5a0a7c75d034e107c114859d086a10e43da87b7279622c4452942101961fd40a781530a4226d2065c435086e032c26384711349086e18389650a66)))) (q (q (ReplayFast.packedGroup 6 0x2284054814e83a71f14219843708721b5c905922923ce1e1c248850503a623fa0e8c19d037a089c2ca879d083e02bc25c89d70cd6277c3e785631bee22c433988a51b3226c449881d08cd727044eb81bd004a005421c8531028a25040918bfb0bb7148c4e742278cd61d6c00d82270bb606744e0879d015e231c3fac53112811e762c1857f138119ae113866b086e10e43d685b70aa119ae1138437087219aca4785590f6e1e742ad85db126202bc4b580a929261fd43e285c7102e23fc3c38ae30dae26f23fac19d083e02bc25c89b113c616843e6867911a64b542e3c5c700351e760de87f48cd7089c335855b0bb602bc298896b0152006c11085c711ce51fa335c2050b76089e0de819d0b2e2eeca4787b5044e07422f0cc7b233e464424691ae844f10d410684390a42244429b41d1804200540de80c1029f06740de8597029d067605781d1096e156c0ce866b044e1782335c0a9003608841fb83b92d59089e6b08226833b17840e884b70ab6089c10784391ac619ac20f80af129e252c0ce8435086e132491f8948833b1f3c2d688b5117a23ac3e7897d033a244449582290f3a0ef40ff872d28521b3c2838b989223083ca0c479d8b3610d421c8df5103a1e722f0c5e1087207446b189110d2f0bf400d45e183a2089c107866b086a10dc2f0923f05f70bec49084c912311786057895303a212dc2ad8227033a19ac00d822107ee178408e92d705fa24822f0c3f70bc200840e880150872358c06084b70ab619ac057869712420ee486f4697886610e40558f568bc30744113819d0cd602bc4dd891b0f9e2b942edc3f7003512ce385965111f108e621984370872472490285051ff5074634b81d10fba008400a8435086e504425985bb27de082411c80c1247e176c4a589491222159423884cd23f9176e2b685db1236269405584cd1ef5176e00d83f70ada02bc2f185d30bc2176c4ae88c7126e268449948c78fa20eecb0344b392ae1a042ad81d128221a5c3ae859d083e02bc21a843708720e6c00d87d112be25444d6895d08e236644e5972910ae1c2c8f891fb0966231a4afd49303a1257600d83f7044202bc3e881a7086a10e4a6e852712f2109c42f881710ae073c6cc81231265255e340947b1379254e3e8801a83e702bc21a843903e5249e21a84370ce619e426089488f473d8c5c98f788d2f51ec34b439781820b6a0e8d47b03a10be626f962683e71c2c386839683a31e8c0f9839b03a107ce00d893505f207cc4e983031239243621a84390e161c344ab47a38036093c0e8893505f207cc34bc9d30d030bfc00d41f38d02157c26481f28d03107c05789912cd626ea17cc7a30cf2276c4e9822f0992069c59741d1926a107c05789a5135626b44d4859b1e6613542ae875d131616b438688b51172231c475801b0d2e5852057c437137e1a044ee8571124e02bc0e889e109aa542445888b3114a238417c898712a62b8c48642f983a21a0421b843919a60be42c6899e85f307444f080af28da006c14c82f912bd254e34089dd03a2278426a89bf0ae2542445888a5015e249c21b88af121b27945be89d51b32093c4d741d1815e249c34089dd137e15c421a8437087235944d784c903a227546698d63130e27943e4964711662384486893f98d6006a486c927015e10e40e889d51ac627942f185d30bc210cc2ed84370cde3d1405d895c83a31a0449380af046614e40e8858d01ae30ec43fc46b01f9074621a89271aca26bc34089dd086e5402057c9270d02277421a843710fe163c4ea80af1aca54044d740af92a621fc4ea81a1015e074434089dd124e26fc2b885e30ba617842ed89e1126a1354031890d024e28bc314801b26ba0be4a16895c90ff02bc0e889530d0227744df8571086e10e46698227033a21fc49a935100c521fe4c380af0d0227744a98223124e26fc2b884351aca26bc2649351288902be0e8868113ba254c49389bf0ae210dc21c801b271a22cc96a80af0b1e334c113898726ba08347d5938521be24fc08e839526f102be34089dd137e15c40e889270bc2174c2f185db12a602bc4ae801b271a22cc96a88b1114a088c25b89d5296e28bc3148931135e3664a30898683a31a044ee89530446249c4df8571086a10dc21c89e50b2e587c4cf88b11166359445292d5135e21fc4ea8cd3291e261c102820f03a202a407d492780360bf44934bbb886e10e42ac95990aa12e66219843923a2143c90b49cda016140c7f549c58a1e3dc40f18ff88d03524c0108433002a10dc4e289e5282227343404b938a063e024e6c9c513ca19ac4ea89e1137e10d421b84392d2626bc265847123f6137c29189cc938b27844df85e30ba610cc21a843708721dcc33486f9138a5a4c4d784cb2446475c2819214938b178c2e987730df226fc4f0866912d627140108015124e030426c856103c6521a4e2c9e1137e008400a899f0fba19aca0893ef13aa254c06089270aca02ac26c8f7a933f178c2e986f9133d268621b84392a19267e4f089bf086610e44f2857d0cd2489c8f28503246926763148c56933317c46db861527a524c621a84371261158e3e78562932f08cc05d927a897310d421c870b097126561d883bd145d1c9e6b08726932310d421c870b0e1a267a497c437087224ba4c5c435087225b4a6e89a689731c3425c497d886a) (ReplayFast.packedGroup 6 0x1f6c6e441a188e210d4057890d0f9e16b445a88eb034210cc34b891d010a11b431981d30e610686055814f015a06844998471125d068605780ab015a068c03181a1035a11c4ad2898a835b10d421c970512e5068e4e8847113550686057870d0f9e16b4a6b8845116a23ac57540ab80c6053c057843708721a044c28cd313a6068449a89db01565ca42b28433086a10dc21c81a3135a132423891c50b5a4dbc0d640ab8d0206844ed8439086e053c4c28cd313a610d405589cb034626b42649616835b10d421c94dd12ee1c34295893d02a20ea4b22872c815710e421b84330156471c8e8848923bd02ae05780630d02053c4c28439086e334c4e98565015606844ed81f50e1606b42f185d303e61bfc37c90852c26355ca5c897702aa006c9ec83a31fa107d63858439086e334c4e986d70db6278c4b387652cb225dc17c889b1162258a0f9c4370872481c2429216834302ac21c8437029e1a044c28cd300c602bc2f185d308660684b9494110df2278c36b922f242e126c8f041a18d02068411389ac83431a0421c8437029e261466989d308e207d405580630d0210e421b814f130a334c4e98565015e178c2e98433240a471c2c591fb0df2278c24d86d7241d02ae0318681087210dc0a7898519a6274c2b280af12a206840f989db015626b423885232e52272c29e88a9113e14c4a7d893c81571a0421c8437029e2614669824f12a200842198015086e10e406089250156089cb948f651ee212147bc4227886a10dc21c81a283eb148cb9441f38d0210e421b814f130a334c2d5858f087210dc66989d3073654044d641d380360ee405741d18f3a15f40e98954833b1ed43c940cb8ae215944e8406380c61a044de4063829e260403189c10eca178c2e987db003643243ca86cf0dfe032c2ad80af0fa2053c4c0876503e6162cb2c89bb12de4e341d1940c81971f6c0108433002a10dc7a280c10c521aa2031c14f1302032c05787c50bc6174c3b986f900c60674a49894b086610dc4b589bd00360c0c48d80bb12b210348c881a7a35212148cf419d8196053c4c080af0f8a178c2e987730df2018c21c843719a626dc2b58021002a06f42ca887d12d60304a8589bd0faa006a065c14f130202bc3e285e30ba61dcc37c8063087210dc66989b70ad626ec2c680cb0ac622cc47088d7295d018e21c843719a626dc2b58773086606744dd858d094e032c05481a111ae018a0cec669137a1dcc21c843719a6008421980151e8a06740de85952a1603020cec439086e334c4db8669137a02b44d28471086619bc7a28959129602ec48d84cd24061dfc8cb414f83a2069c0ce814f0cd2524c4de414f83a2069c0a7819d015e1f140fa8433115e46420fac94b0ac226dc2b5875b03ea508445288f7127d07d624288af235106760d381f3029e02bc0e887c50bc6174c0ce86f9137615dc0fa86d50da211d411385770b36252c487875b083e10a421a84370872199c3bf849b091e12a4b2388b1019646648ca8f53114a230c0f194210c323f74a5885ca88eb06742f185d30df2074405787c5034e07d44dd8577086610dc23a877f230e12248c444759376089e00d8c6b27aa4e320fac9bb03ea10cc457919283eb1d6c21b81d5115e46820eac577090a123c4a39646834f02bc0e8857d03ea069c00d81d513221f140ea9649138e25d210dcb7326c6473c24b8f6c834f02bc0ce814f03a207d410d85610bc6174c37c81a7044e006a0d3c57d0dae1f143ad8433086a10dc21c870b0e1a24344b881a709724cac0d1898a844f15f436b87c52c9223f4475964b074624b44b98527044e25c210dc57d0f8a25f44a189d9003507d60fa8475086a10e4a6e81d10afa02bc3e2875b029e107c2cc8561129a167c10d88c3124e524c4a84599886a10e4a6e81d10afa02bc36b87c500360754b2489c911fa23ac1dc94d883eb11d40e880af029e25f42b081f5132112e621b84b92816229447b920309361e1225cc48f090a488a23ac1d10afa02bc36b85e30ba6067437c8433086e11d490591e7090a487223ac43903a202bc36b85e30ba6067437c84330b2a25ac0f188af26ad086e3e288f70435089e2be875b086610dc21c84df0b32478490388a5091e23dc3c2421bac92006a0fac01b03ab1d6c11788f483a3067421a843903a253744e7814f12aa02bc4e081d303aa275c79988f909be277c454889f29f61fd20eac19d1382053c4aa81d3086a10e40e894dd139e02bc2d28561035e0e6c4ef89b10f9e13242d688b511d6006c0ea89410462056c10c80d705fa24a20eac22f0f9e0eec23a41d38ab6086c0fa41d1829e06744aa89c103a2277c2b081f5033a053c4aa81d113be15844eb80af138225ec1cd89b109723664454889f044d07460ce814f12aa074405784b91382107c21a84370b361f3c2e389d70aba3ccc4e781d31162230c33981d5098226c20eac55d1e66273c0e981d51161171e05787cf0b3606744bd814f12aa074425c841f086e10e4acb821b07361eb43db855b136213242d688b5116223ac461867913c6006c4449614844f0be42ed41d38b6208a4295894083a310dc21c87570eba565c4eb414f83a2100c3ad819d037a089c2ca879d0bc6174c37c80af004200540e9814f10fa25ac06085c72a16205c4de88ff15c5053e0e88403015e1f140cf89bb0446)) (q (ReplayFast.packedGroup 6 0x302c1c949438e924ec24a0c6010e0124fe0358d0c927b191c32185e8926f23dc3ca493584624d340f24435886a417a070c0e1004d14ce0d785890a6524ce150958d0bd124c605e80b510ed24be40f844c8bbb1774312862300de009a2b4c7630f210e8e3e8856907461c34a38492da5a2334a495c7bb0f621d52494c3511c660972313c625048e18043a092932e2a197c2f444398c4e5a420d6c4390359249e1d78d92924b0eaca264015802a2d4a491c015192918fe00a863e92430054a52491d802a35aa48dc015180d116600a84588ecf00543b341b7802a06da45dc0151175246600a966c922f005496e4915802a51ba488c0152dad1c5600a8714921f0054b78490d802a50e2485c0152e6923de00a962291eb0054b5248e7802a59d2470c015162d1c0e00a870291af0054a7648c9802a513a463c0152575230e00a931e917b0054a1a48af802a242a454c01526411e6600a87989143005497d41ed802a07b2444c01525a521fe00a926c90fb00549354877802a49ba013c015004d17a600a85e890c700546a492db017d217693c8bff2e4a5c8a422c0150102317407d48138496091c1e088129067040c35b9156902f30741e746578446195a309c7cf0c2510f624f843c8347088c0d145e580e233ea2ccc5e50b3120061e088628feb08bc43b47d58b4620ca3e4c15f1191014e0298d208f57014c6e8479d80a6332a3c9c0531c291e1e0298e108f0b014c6c2475b80a636723abc0531a851cb60298cf68e0b014c70b46d580a637e2368c0531c191a5e0298e1a8d03014c6f54673802a10fc9ca466b88424d4a333c3a526f903be11680ee8caf1f24a4e46138752256a2f1c43b2ddd176e87c846e8ba71f3c9bf45c7843a4c6a2dac3bb287516b612086568b331c6c6f8458b87e65b322c0c1a92d510e861d094a28ad31f44b0a4563954e4baa2b0cbdb1e6d14f60a98be48a271f74a3244bf8f921eaa25cc0531b6912de2498ed288eb1ae40008822887f091c12492b70f3610fc49182fd133510fe3cd82ff122910f624984ab1edd10e625f88f8886f048403a8178886b0cec81c40d5a15a417c1368eca80ff092c124937680f3005411b80d500f201fca1a949481ab005407c93a901aa50d20f8c01503e110ce347962c8853189499d439bac7e184ca8243798e6e1d0c3e0430783c60bee04e943085f30d3c456803710b9093e01c95ca8473082410781e6844f1f7c3a986aa83eb399c75886b91de507ce2b485810aea327a0e8c403178d06862ac85530ec6165a0a7ca6506023402065cd1d1931006e26c84cb13dd005600d82ff002902b62fd8440815709a4812401583a202b400a814f0d2e02ac4bb892501960684127852f139624f44ed8155045205ec40788b500361f5cb8b85b483ab09a49c5414f802a14d403881d1015a0054065852f03aa093c0a789ad127a25dc4e589bd13b630143888229099215c42d788b5108209cc1bc41d583aa24f403a892483ab01c40a741d1886a10e4a6e80ab1396068449e8153003602b400a852f137a276c3eb82fd26da24944a8824f135a035ca3580712c4106b638882f8834715d498140ad803600540d095850159068629a8014815b02b417f893c829f00542198435060d032e2948014815f1f64a8a40ad876e006a055d5850029018e38b8390804b1c2c010c4df0a2607dc9ed4015829e02bc2f180250ba610cc00a8435086e10e403180ab019602b40d086f9034600846698561131225fc36b932b090a07cc2988505028a4002010c0630156032c2f185d303421be40e881a3004202bc21b84390b2a06b40ea849d044e481c0fa8f76844f10dc21c85031389075621984370872471c8e786d713ae137c2ed41ad8342018c05580cb0bc6174c37c80ad015e10cc2428489035a1b5c8f64021804210cc00a8437262e0754a859451090a03047b341a380c606840e885e30ba61be405580cb015a053c0578433086e10e41138cd30b1a245c0ea86d7090a479a0d0c0ab019602b40a7843708721f6c0d181a1044e334c2c782fb04664ebc06b887e844f260c264897e8347089c06580ab004210cc00a8437262e068ca08950b01823dcc2428f668347032c21982270346121424491e4834712dc05580cb015a068c26489a9029e25fc1138063004a174c00a84370872481411c81d509be52e41cd89a6834702ac05684b7044e018c0a780250ba600544c189d11356068c4d0823903aa2724a5c839b8a5652f40a2422780c6156c2b88565034212dc4e841f58a0a078c80041d5886610dc21c91c9240a140c90540cb8196018c0a785e30ba610cc21b8439238a47ec0ea843d087e14149018ff70dfe52e41b1912720e6465c90082cd104507562198437087220048e241ad93ae11c44d840cb81960686a4980aa8197018c0d0855b019612dc0e841a1829e10dc21c81a119a6260c0d68439086e334c6b187630b4a02ac031814f128a432436787db015e1a149d787c10c661c149b941ad815e053c21c84370342334c4c187cf00c6178c2e984330df22eec4c487570dae07548ec41a1815602b4055814f015e178c2e981a30f9e16b445a88eb034225fc4d481ad0b1e163400d876503a61b3c37f965912da1c341d1872c83a71d9486441ad815e1f3c03185e30ba610cc0d686f913621b5c3ac81d523cd06b60a7897f0156) (q (ReplayFast.packedGroup 6 0x14dc2c687230e961dcc9d18d529287121c6dd88609253340c12c807302d6064c6538287107f015c69d85f117ee351cad98aed1aa6086c69947bf9a8a121c43087191ba617fc3a995f91a4656dc3dec05717ee383cad98aed1c3a086c6c347b98f7257a4664807304fe35023dcc48710c21c640398485198a09fc69d47b38ba2192a12fcd472b76342a12cc0731a6a09fc65e4211850e340a0b7c9f7077227b2095c19b0a6d01ce12f812b1a0601cc97b8958825701cc095827b04f232f2039c2110f7a01cc681816f11ba09ec662421184221ee43d982588f7b1ee43d987bd04b3011c0d282588f7b1ef466b84a9195d08464b682108f7b01cc1468d028e9301d451444fb8d6a32821f7d3650725097e3d987b904b31e4424395d710c1086e2fd89748423121c43085a5041608440f285a30f661ee46b94073842e1efc17786050f7e1ecc3a986a926c9015e12f80730b8a01cc02b825f09f60c9c24388610436330465b8cbb06921b04659810d247632bc4a184948437086c681807304f6237210dc07300ae097c27d87490c02086c6ab8d32843701cc300825f0e9213ec193897b1aae0d24af98d0e80e7015c0398d531b8a0d2427d8d911a5e043412f8327090e21840c9923b267e3424048c753092901ce02b825f0b46169c0398d37069e345404887532941024602b8d37069e345412f8327090e218424a8ced03c62f3a039c057090e21841a5834d1a1601cc24a8ce503c625da039c05706960d3412f82590b46169c04887530a6d015e27d807300ae56cc5768d9080af01cc27d80571b22182427d8327261609746c0804719d212a46c7405780e60c9c3dc82110b4a16a410d83ef00ae1814985825d001e004402383232ba6177c6848de70906124470540578f72084410d83ef00e60c9c41f80a900ae0b6cb9d4057903200c44948d0304be25b43de8e291aea33746f3935908620414120808b00ae4fc4479492984be0c9c067930b1bce12a471f483f80e6097c19385a9107e033c98593fb1a12173c71f92d112b520fe3dc821104360fbc0398d0304be1ef46848cdd008e24a413d8d6c8f7b0c9c30487bc843701cc10d895d107e23724aed5d5064e4c2c4ae421b92de575403983272616086c12f83270d82250a3dec97d2ba501ce12f896d0b4e16944b395ad0f7a20641a6897119da25bc6b7824100e525be193882185a64c22039c5a50b4e097c4b689672b5a1ef440c834d12e233b46dc81050d6a10c468185ef00e625bc4108973198200ac02b800b012a57a46d949738b4a169c12f896d12ce56b43de8819069a36e428386b50862340c193930b27f636bc2e689991c4636c24b8c5a50b4e097c4b689672b5a1ef440c834d064e4c2c6d784a91b8525be32a8dc292cf13ec6be834d1a1d1ef6193860504be0974006896f008e4fb44b6930b12e61ef41a68db9198236bc6768db10862041428385fb00b211044328dc3102a35bcaea84971b651ef6193860504be0974023896d2616346467084a91a59097e12c832704be36a46ca834b069a260212fc25909f635dc10a87bd12ce2374130839124aa25c412c84fb1aee1b0419387bd042a259c46e826107220c84008831f0c12097c3dc821107de57541698d9b1b4e125c675496792b2180412c84fb12f235da27dc32709f60ccc1988259066a25fc4b389819a6a20649e88d1292ff34bc6a9897f1acd259e4b395f308ca34b468c849b1a45259e24388610b46169440c8ca7092a583c67244fb860a0c9c4b3833b09f6371424388610c1204742d1820b0422169412e80472b61259e182896692ff36a44a48d5292ef09641938091028d259e12c8d951a2a25dc4b38d37129220624bbcd1504b257cc6ca425984160e544c08977064e25fc9f682150f7a260c0cd8259071e261212cc98112ee25fc30283270f7e085c12c825d002250acae949858e8e497a4c1c98125ee25da4c0c977064e25fc4c0834706824f4468a498192ee25fc19393d1130234ba4bfc97710320d1c19f897f11ba37124bfc97710320d1c4bf8981867e37124bfc97710320cb419f832704c20e546be86090f7a08541c886c1064225f6008825c92f71bfc3608d7c92f31d1ca5c497792f225ec1ca82150f7a2374300874712b2598c4bb497b92f60e544b8497b872a1ef410a8261072225dc4bcc9791aa60d0469b4979868a0cf46e24977872a4954adf8d33065234da4bac33b1f5d25ce4b98039005e32ca4b9cd19005633124b8c97112e6344c19e8d1492e70d0c1a48d9492e334d4685833f1a6d25be2d385a90c46116a4b3c9671b8a0cc46c8496d9292359a23ac3d508e904b601c812c92d71d4ca99496786720d2c6be49638d6a1adc6a38aed1a65257e19d969e92b7256c6f3495d9bce38fc4adc48f1c15256610a820b0e8e4cfc235819a92af1abc35a86b7264e3622493c22f0e16249a4aac1930ea60f42048cd0b032634d202bc05700b20242255c00d2ab9121e2558487093e124c6fd44879c12121c70c44ab8b4a16a49708955093e12ac67c49559a0e128470c495387220e4c1df832292a31f6c354494fab4e29f41fc8a7e91fb230c490402191fe215c47e889f00411c463889626929b00f4a4f494b8dea1bb42f449498c0a4be24a3c6b70bea1dfc32a86e711be20b441a800689cf041428284e6859718043a482ca928b) (ReplayFast.packedGroup 6 0x6c403942f3816e0aa477c82a908da18bc17993fd0ac614a417b42f3a8e60aa405b804729d10afe134891510fe01ca156c20903cd069e3da87ad0ea902de0d382a9055a1a146a480b72716269c25840bf8a560f3a05bc2ad057e069c15480b700921a146a49496816f02fc05b87c0856307840ed8072816f0bd415686850d521f6c1588625034e352415f80bf05520b1c740908101da525c00680b705e60a24529904f080256449278a3885eb0ab434286a90fc61f6c61782b10c4a0afc05f87c10552069c0629417299202fc1638e8121020bcc144904f2b220fb4a0f8b0109922c8a160c2f305ea0b02158c6a7055b0afc0d380bf055223ec06b84b100920ab482e82b111ea40ba156c1a70092035c15f80bf05520ab4163903511eb026c4d544b1896202fc3e0d03f20b912c616380bf055a40d483582bf1d024204242907924f25304230968085871184a6042c193fe105452942bfadb2069c01e843f05520afca1f87c1034e0afca1f82c2857f0b0416381a7007a02fc21f82a900c223ec06b80f308c6530447a809b004e42048388279057e41e4258892d08d63c52496c2f3185523d616082c7055a02fc81a42c1adb2069c05f905d056240bc04d803d087e0aa416088f50f83035c079807b2c4a0bbc01381b10f6e1f0247ac0bf1332069a161c03d19010b060d3803d087e02fc82e82b1205e026c030802705c2415c15488fb01e609e423194c1057e122482a42bf813619842f3892d09050aaeb7983d0834f4e9405fc2bf05560b0c1608f5d21c226b405f81a68f8323d41f641a7a156069c8c8846904da3b220d3c09b193a069a05fc0bf01ae26b416182bf055643841608f5d01360aa43e09191009211a44d547c1a3520b8c06b9633090a49e48cf40bf85860afc15590e105823d7415480bf23521f0404d8485193a467a05fc43f01360b8417180bf29f11f064d09190817f00f403080bf0f82021a4d6c2c3057e5c9a4d5d63d01f91f0611887c0935345441a78fca92f325e48d549a78092030a4d2cb11079d268602492a2933f187c2f44999855241741588999205d266e294845a933300f49514991830a0654039498b868e417a4c4c6c30185261e48a8072930b04340134983930626144f5812713cd2616091812513f5260e4f88a29024228024c0c20f0426046a4bfc7670aa125f63d787bb0d5125ee3db86cd118525e61a78fde92ef197424143e787ce0a9a2abc7670aad256e1a882de836b06d40c4c1b1004d05fe022817f03121b0c4ad80c103ae097a2d3c5a7299125d60af811a92e70824a204971a3c6119c77a496f826e04fc3394237846e25b606b8072886b26d421a8f9492cf0efcb584963824a0eb43eb84072ca50a8e15181b528aa0bb24aec27f05023bf24adc43f0d86011446480c092b30ee4af349578ce60bc24a6c06900ca01ca4a1c20f25be494434384c489cf1ad427343e387c601ca49fc04118051ea626587a8923f17ec9dc48ed86764d1a30ec50f0c3a4c1c05648dd803a0522463c8c711ba40442848fec91bb13f427f8ff4918f403480b48a181c64d0a43dc7cf27824a346924879814601ca431c34f2ad1218623f847d0cba155202bc057127d20fe02b949e9033015c4a6462780ae189a21cc05708710de602b83788f83015c43147bf80ae35323dec0571b59005602b80148f73015c530473b80ae1cea0c3c057030d150602b854083fb015c0fe479980ae21e239ec057123d1c6602b96768d8b015c66346c380ae57c2356c0570d85187e02b97148b8b015cb9945a980ae35622d3c05719e5169602b861e8b47015c954449580ae1b12243c057118d09e602b94d0831f015c0c7425f80ae4dea12cc05711d9086602b9336842f015c559421580ae1e62108c0570e79082e02b88a082e7015c356412b80ae49fa07bc0570f8101ce10c805781ee015c24d84852c0a382202bc0f700ae05cc39180731c1e56ccadd8aed1c3a04ac691407380e611ac681820b1c3a171446e82791b3d082e0b9872300e611ac07b80570a061ad4b74931d103200ec6a2417381ee01cc2358d030be2168c2d38d271a4656743de40f781ee119c03940f79ba603dc6e784891bc503de6e995e91bc6128c678407380e603dc0398cd708ca331424d8ccc8257255cb7440f7892a1ee4657409188f63d12039c091050601cc65b8091072a121c4308217042a082c2d4812b02e604740ba819b0422117438c95c71a7e339407b8d412b9a3512108c72300ae34ec41f8d030e8e354c4b196e882e704ac3918073196e015c685825f04b2340c3a384651aa634ec4b1850322ed04ae039812b1a0605cc68584651a76351424e821082e702441ca8172825702441ca82150b46169c105812b04b301cc31984950423250c672409180e608440488d3b08ca169443d40918b4a01cc1088ce504b202442d280730422339412c95f912b217dc6a742118b4a096424388610f7e0844afc95d892b34cfc0b5849d0f7a348a108c753042124a628186b522ed1efe2d2848710c21efc08e95d88f7f16946578259196612540c98753267d16962d287b9890e218438c8cc5128632cc3dc8073196e015c66087bf10520afcac347bf807621b4a7947b98a1e141466e95b3199d169603982590f721efc681848710c21c644948943194e0a1c69d8057090e21842d185a70b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19142f445d3960e2e120eac6a708ca30bc44186a70c821914b6c80f913c6505c0ea93f728e6174c2cb85a7a0ce09fc57692cf0bc6169a2e9c5e720264d3a2d3c4891d990e8e4f78e9304d639f217bcbc7171507563ef82f711061a9c31987df03aa02dc5488b6117062dfc6cb827310f50dd605b837482cb059405841d5874630ec320846b01f2505cb2f85a703a90e8ea498b651742534c05b87df151e4e2c13086a70c662a641d18a7b1b2e2daa1d1ca9921be0e8c5798a930ba62d8a5b2c7df174202dc6038b649827103c9de4ba1a7161a9c21494728fbf1f7c05b864906ea1aaa547c3b7073e2a3a5b2c0b7152a2e845b283a104c24e2a5b6c40316d9302e30f93b097530eac1dc8a2e960b2c142078ba8971f0fdcab24a9995322e3a603d63517452a6e09c8141004d29ee54d840f14f530168d48f5509524622601cc03180a416c1418ec6980b0a141478e749807453482182871d652fee287850723152a665c18a99160a59a45d44bf9827e04dc0134bed8936128c7a84b69adf62e0c1cf8b6897cb04fc9cc4afb95f62e0c1db8a9895f70ee41de8a90880b101412845498a921632579cb0515e62bea11fc6b7085e08fa5e3c57126d12eee75f827b214d2e6643f802700e604541c94b93879e0c941b24b73874a2fe2565c30d13a9265630f86f88e3b265438e83ab07662b2a38ecb73145d115e38e845696e70ef41dc8a9e8b6b054c2da440da4c210325accecb1d7e398471b8ea096a710fc4918790965f1f6c35187b72b9115762ae8b4a965b0e441c9835107a10b3e1c88d3907250ade15b82cf1e612c8e43f887d079d2c862e685d90df12c668628b17a18242da576c5e31dad2bae1de83b71655100624d8489230d0ffe858848f21790fd61ff83f5163210045964ae985763cb215ec2bd05a20aec79742bd9eaa0af486e4ae588fe3d12571c6b721052b16790848b20f12ace32f80f694fb420478d849720e529a6b898ac68d4b3d1cb6e463f8fbe18fca8386a50eaa19fc4a54a659e3e0af48194a618e42059c1c883511839105623d847d0b9e003c06443e382ce0f8c950440d945e0ee462043f587ea1034590440b929e2a2a1ffc40b082a0ffc60b4a018c3e12541b6484382a2210ca7249f784264a0417749f188d625ca4f7c27f04e6409a4f5c07b285d27961398fa693c7181497149e18f9a1cc22ffc5fb0bfe5b8c84849df8c02187c37d49178f6a277a058c0b1122d277e33189b493bb1b0c0634169802e05a24edcb5919de2b6a4e3c69b138d276617582ed00ca274a2e2c7d90b89275e170839293ab0efc9c749d3843209a24e8c50b118d273e463850f26bd22ae455871d0bd118c65008a4714c6586c533445788ae18c24e5c22913d927262b1846c938f488c394921e938b011c95149c18a0a143c7c249bf84f24cb24decf031e1e140c78349bb9376142c286915e93774564287917c936f14247e949b58e3e1c6c2f449af89aa26ba4d8c65d01ed26be26b8a5c8e8b173c4d147398e721d1407b49998a1e14348f24169803a05a24b4c73f0ea203da47dc87d046d23d6104821312de066a434c43f11121f0238acb2907fe304a17ac23103c90bce5628130858b1c543aa42c18306063403941efa07a3d2205bc0b7055207bc98492d9029a0b120f7c0b7055225a4976804b1ad2181417988f503de3be447d86490c824adc9448213058221a44b988db135e2c449a782f485830aa41798969016e23d40f788fb25da012c944820f041207940078ef906be269c1608c9d05e925a615480b705e623d40f788fb256e4a24342820f013e2664020891901924ebc2e787ad29d625a24ccc8f5058907be21f80d705de07bc46180c9001e0104a24929715d123d605b82a9008e4b8c17981ef05de035c47a42c988da145c29b42c5858a26c44cc82c9051a46ca4d8cec9059239224d6d2791e8926661468f5a858f26647aa42c5858e0b1472a828d1f1526863e087b5015d24b63b287c085e702dc15482f3134218149c3814d1df24b8c47d89ad125a26c479549af858e0b141448e54925b06f405b82a90c0a03240258029029a0c9c9c3837125c63be46b4835f06a224b44d782c91fca46448db861d221126b605b89a10c0a0aa49718f2b1df205349c382f311f626b44d8cc2f25621ebc9b385e71e8926b605b89a105e623ec15486050192012c014814d064e4e1c1b892e31df20d7c1a889a7058226bc1648fe5232246dc4d69108935f3c047a88f5f1e6a26b69a3850f13574d8405649a7887e1f6c47b879093430bcc35388fa925b0b1c1628e551ed63e3c786892d1e7d266607580e71d8124ee316893a90d321a416382c51e9d23d60f78c7285e702dc15488f505e521a67a182c9229d0bd697482c9294d06860d0858e85e702dc15482f501ae0bcc05b82a901f221a42319661298258dc8159268925b00bc30e42f5925a011c06b843f1df2598498485cf03de35249fe89a313324e24079891910fe0bd24ccc43f282e11b4036926711ae0c34534492d808e035cb3085cd0b9e07bca628d4927fa268c4968205282e06c4422492d81ae58f403942f3816e0aa417988f58c0a59823e0c6f309631f643c842f38d4e0b1416380d705e63dfc43480f908c6530481542f381ae02dc21f82a9008e0bcc9c480f32cc2173c0f78d4912324ff443f89a305eb) (ReplayFast.packedGroup 6 0x53f438a96fe97e3118ca6e40fb848e0e0407d493f86d224fc1b24b93874a302222bc45711112cb63b380f68d831b0432e803d010e54e4588c03d03ae077441f49cf8cba00f4043806100be33d41c846c18cba00f4043805d00c2017c65989cf17e2344c1c882e905a60a641b783650d822e4a4e7c65d007a021c030805f079e2fc44e78b2d06aa18345884d13a51246725f8c65d007a33d24e7c65d007a2fc2463c12b02910c664e788c70a1a0c62684ccef0e860dd430f8c5706f24cec32f85cd1a120a9a5a3cbbd05fe2f5a1f3c37512d20f9c17643e387c62d1a687c9b108f534366ad85df177d33be65d8724951b2d5c1db8a8c822b04540888072955726c42404a9187620eac548439987620eac1cc8aaa8cbb119c67742118cb2197410889b293e7418c4f98f1a8ad315a42cb4cef88c65b646774ce78fb21d52660d53d19ce33024d8c6591361120e59f8482803f58b400f4d0b85fe5a62684c7650e01341e2a184f4944f341c26c84cb144d341e51684cd1799340e145827d20fd34065f184c9179933f61dd966499f717141e34739964e412232dc65f0cb61ce2667c4a309123dca588c08700c2017c21f83cf1622333a4d2c9a5198d195e32b8c8505fe19a461c43e78cbe0f9a673d53d19ce142c9194cf9876e0e7c55a4cf7a98226b267ac7bb194933ce573959e99df3d14677919d298249e416d401f803e03da678cdbd298133bea60927905b633b61ba93fc99d726b416d45b5adfe16d2600cc0101ed33a649d82e301ed33962c481ea996f0a7465b4ce1954e179c36c4cdd8e2e235a66bc5372542306ca6e4cd3814e0b6a4dcc9c31371333656883b72b252d86a609278951f2a3c5b083a515212e561808ccc8b6b2e045d28a970b6a2e525f8ccb31526021c48c87bb29dd1ece2ec87b2955b2ab45f883a51581333e4618ca5952632cc48c4aef98922d3457796691949195e64282ff187230cc59286571819333617f8a4c971701045c54ccbadb24672664c8e10989331e46182ee998b52cc3814cc1a3d614348f142cf861a0fb43da82ce997b307429b4cbb80c2035c8594cb784ca17a265ac87f071532ce0089340988318bc2b1495382b6254a4a3c335128d00862b38020849f141412748bb887e22ea5d9c5791765187601c861c83e301fc0f84921aa1e248248ec43f1239246e2e7891a92bf143c4af48a9887e22a2040c04b01011da63b48c40938b0b4c92d42a385a6271206dc0db0545259e0ad896685970d541654cb1807653ca657c5430b9e120400e85d109f132b621f85e88127090404948d7acae235a473c43f11cd329e05b8afa992b0d4c7d38f9d04de4a5262ec1e103b6206261dcbb30afa2d4260bd4cd17662cda5c5d34b27752c5e1de8a50960b0d241a58fd89527003c99e4a17942e0bf45bc48fb960a2e0a44bc897093632c244bd167090a45c23e1cb8b18b91e6e8d591890a1e3f7a209d1551f9e143c8b94079a92601e2207c6c1152508dea778b9880f3561403c41d5992a104c204840f161901e60ea879b02b601e44be938f033208da256c7c3095907564be86a70c8258dcb6c9417185e1e6c03c81d5187602e405989d107a210fc9fb8c170d0a52cc38182d311f617a2184d573112e0c22576cc4d0afa30ca4f5cee704fe41f24e8c38f2cae21fa4adc43f11920bd247dd6790d9a338c4ba4079ab0a01e21bfd56b0ce102061ab95ef0ba2097203cc0810496075403c8011003a045447d43198a0227448f042a192b62c5c1398aec8103075412580810f360a8418788bd017202cc43f837f12fa098c1c842a18f36020435381d5049602e4320864504ba27ac18c85e905420b5a64cceb704fe41225c5cb8b0932127c8ae49eb8f360dfc3538461168e14da1bfc1d50102092c3cd837b0d4e0dfc1e8830f117a1184b44495b996a122413f826b1d190dfe3cd837b06fe0754059824b017203cc07889eb173102064ad824b0f36075486b80f912fa1a9c1c8806127ee0a6c64c808111ad32669f682de92b707544ad83d095ab0ee41db8ad494d329a41db83bd18952c9e140916e88272f042098b26992b2d44626840717cd2436b2b890c99170ed461b4c83875e0eb456e4c81a54e19c25c5d17122aa12948b6479ba8f6561406b879b2832236a3cdc6a7271610a4a0b81d527c630ec9fb8685182e499c6b2972b0c4a0b4c3cd80bb171658dc23285970aae3174a6794a918f7410c13f8eb298e7123c8b14c6ba29e451c24d914298cb3adc139909e98bb45ec8ac849b22d92d961db894f16c9310618a83ea98775b6407c4c1783aa0a749fb41b38a8606ca556c3b7073e2ab2603d14d051a3aca5e4d09b04ea45325dacc6522dd0b5693c82d496e72dcc5664b65876e2d9455e4b1b96362ed45e083fb18212ed65e4840717692c6e5938bc916352ece2bf858319050c4e18983e897431e5c2b4c5690b1d07460e88bb28b17162c6454491892239342478e54892312a42488ee0939f4d7c4e791db118d2e2e5bb9585079d2dae13c87be96cb0fdc2054b6384fe4222583c5770ae230e24eecee702ea4012455c8ab01ed195e201865681f703ec00a89dc95e729ec7398273203d08dea0b823695331f6c3ca4a938d7e046a4f7c43f111107564f793ab03a929ee135827f04fa3a1a4f7c08503a921ee052847c83ab51ec34281d48fbf)) (q (ReplayFast.packedGroup 6 0x60c3614ce9803e25cc9444bef827a24d258ac0bd016a21e643e9332813f027c43c4af3874a2c5256ecadd15820ebc5504ab78f8a557a556c49d242a1414804401fa9262ab4440801e95534cb456b47838f06460c3c0917a8cbf197c1db83a517dd197e55b839f15510f961f2865e955b192400f49bb86322ab2278d189232e123c8d4401f803e236c2788536803f007c353467f83c650c200fc8ef15e61904322846112fa10fc3e1894f013a14dc00f89310a42356c2a1867f12a2163200fc09d12fa165c3ed928b003d26de4dd8fcd136e3f62579caf311dd2ace55989a295e7278c5794ccb86ea1aa265dc7b512192bc6050848095472a8c65d8af1158d32ee1da83ad18950f76a6195a907b9326e19a834d1f752a8e5178bc107762a8a578c3af15e131ce65d8c9b094a31ca65dd15d22f612348b34cb391d21caa652c0bd016a243264dd1590926454a64ac6c301812c5e7b08ac1077a30da345c61f0d1505be0b783b7162d2afe56a8abe99031a146624c6386ce552c1b74c5d82720852614c27d051239ea611c047279d2c7e2fb8c8108812af63428920929f225c8ae925d22a9102e4a7840b159a0fdc55e46c1963e1b025d7c019175d306624b916096e733e45b9465f8cbe1dc260ac1e301892ea65d4909494f72bcc53d8e6e981316942f44bdd8c064d92256c68f01c60bc2066c471019a12b25e5c62517b92ebe00b81bb12992eae4da838c973317c42fb917e9717045419246e982564ffa371c6e90b7e1b8a5a3c60526c9117e22f94c0953f45bc75b828720912a761a5914687330e645a38a9f073e2a725a3c3b7074a2eaa4a0c7410e6a082c30f8940935326a48214a91822a0c8a546ca91151928ae26c84d514552cb647084c096573c840e18fa08abb2cdc61983f7183107ce0f985730ab92c4624e91908d831b0460a840318a52b8e60883fd18990cde88283371fbd2b0e83d85051f31273e280918a92f30d2cb61490392f2415a447c903111e273a53ac4d92d8928f651e84d70992291251ecc29149927ce53a83f91479273e56191e509463d9a351c6a325fe58b24d2cf9b1f2d25ee2db8b2d0b2924fe2658c58835b2fcc6228c3d035a304248bc4d509962f2a451d073092e420243dcae32075211627b83188e7b41ec2819082886b355421a46fb9e2e27ca360cb1f165519760e481c31fdd0f8e347969a84f3567c26140f3841a3572078c4c327210056235801480f71354a54405f8f9a377200ac05f0cba10fc03d82790cae22f4059801501e203cc01e812b07c61bec3608c668df71cfc5cc83c687c7197421f8657117a03c407983e30d8221ea1f1c65d0cae1d2c1f186c185a61c921f1c65d087e195c45e80f101e60f8a32bc37518ad0f9e3b3855487c704541b6405f8cba00f4659805f1622051202fc05f07c6005402f843f0cba00f4652892b0d1a1a244a5405f802a14a4233827907ce197401e80872a721cfc32e803d010e017c1e3839309ee1d2cb6c8c5d0632053a1f3c015199614a4233865d007a021c13c95392db219741f382d317150f9e32e874b06da317427b8c95029d09e600a865d007a0184043852f01e203cc03c824707ce02ec45e812b04f2045423384630cae1cf465d933b29820b4c17192790b9a176431683650d820de4380878b0f86342c5d746c186ca069c3aa92450fb22d1c61183188caf197401e8061010e03cc0788247117a045409580bb0e96195c1e38cbb05a60db232bc395022a09e40958079070225d445181b10b1e0c643cb865687cf197401e8061010e03c40798079002a02dc1ba88451a9204ac13c811508ce0f9c39e8a8f127e342456b925917190f9e32e803d00c2021c07980f1022a09e409583751a921d2c1f38975078e4e241b6401588ce005211bc7bb122d00564bd865d002a08dc1e686c118ce208467746c1802a08dc1e6897b0e3a197437d8079017632ec14c86c08df725ec03c80b7002a1c7432e80f101e608dc1e693091a2e0dd465d933b108a35242e685d70bb2045415381b1210a1bec92c924516b525ee00a8237079a0f8e32e803d010e018402e82e91042319a11bc015046e0f8c03d865d087e22f407880f3016600f443f8073036202ec03c83d10e3a1b0692c8b0f18d50f8e00a83e28b6b2b3c29b43e387a2273a11bc015046e19744e780f101e601ec03c837508c602dc01e80710e3a345c21f93fd108a352413282bf07c6057c03981b124b216d211bc3d1002b005432e86c101e203cc03d812b046e10fc45e42378cba005436080f101e601ec24380cf86ea0bb200ac6c100f6033c00a823690f704541b242378cba03c4079803d087e33bc04d8027022a24fc1698364802b033c360807b0cba3024360807b0cba00f4078843f002a0dd463140cf819e0f3a07dc0392769033e360865d01f602cc07880f300f600f421f8b23117a09e408a8237019e0954169897a846f1b0407d807b0cba03cc0788079087e22f408a836d05ae00f40598b2300e6118c45185db10f606c413c80bb053a269411b87bb18ad269613289a50dde59bc2f449a5816e0c9c4d287e50b6e17848338b1d05021a7ca88971f193526961718a010ee233a24bdc9a527fa24ec4bd4b8989922e2207dc6c100f6197407880f3007a0f3c03c80fb1a2d302621f88bd016600f446b830f0f760d9416993fc8e2b) (q (ReplayFast.packedGroup 6 0xadc15a457b8f522e245cf4337866e40ec2bd905681eb22f407a49cb8fea272a563c7f5158e08945264a338e1a28ca6d7c213023603825f6c62b08b52b1e3fa89cb158d0af615e96da96232fb45884ae995d23daa6d6c09727c136a68118e7704d63a2a588cb111eb9369e7bf9009038646a26d2d0ef01163daa6d0c29d05b5367e8d2921d243644bc4a390f29a833504b084d559aaa0a3413a8e929b3b3abc2528eaa896f3b5c25b8ecc9a0712942478ffa978f3b5c76684971c952c1e06281e113112bb65838aec939708b44e54ba3aaea36622becbc70afa2e8a58ac0c5008a2c523e7c5450f9d2186430855299534f84b9682ea993332a453f4c299852326239ccd030e71366e5b18ef49b3301140a44d978a6a1bf26cac30f1901364e3e290be9b233b1c13990a8987754c408d456d964254c420641f38ada07ca16ad2d105a906261f4829f0311305e0c58045030204f464a4be7833e0f82531cc17299a30ea52aca5514c6133462c4a558992135c52a4141828204e46404bd9826a08522bbc281051a39622b8c57117aa15f45f345718ae215dc5ec4d6198c219fa697d4c1135d31be20580750a012f4e89791a5066241f22bfc57f17a52abe637836e953f2abcb864981a952135c2804957953e255c77482851cf5255e147828320fd0bc6178898112ad114e2298cc899bb0134b7b4ccf9dce41f4143921888eb262caf7924485670acc23a4cc7a956262a2bcd5391ac115b62bc856c99870d4c69743dda4f20f725e4c10b19852d4e24f8cce96930f0466e4985887e331a4a3c2bb128d246e21f891a9267092c4c242bf848e0afa497c42d125d01fe03f893290670cec4194475866211d233bd4e317910cae3ec8b5283e70cac0f98b488ceb19d433b88be8d9704643658d7e9b1f393c1438f7c9b1339f474185091ced115601384552981338636c8ae719c1361eaba80c528da0c9213cc27909593616b60853697bf135cb5c455f97be157c5ea4a1d9b0a135426b8a1c9b0b286c26c8b9e9b0357bc95e815b0f7935fe33988c305d935f6281906498db52cc13187bb12192c1603e88ba93532534134498b935231b4582898b1f292c161a0833f1f4526a64d48b0520a20d347c94a9d80fa009a1a2ca9d1afe0d041a290569a9b4d946a645638ac611b26bbc0151abd35d636b8c8c9ae7357c9b28a7a953b35fc54e904898db0d0c19e83451fcd2b8e5718eee865f0cbcb414a779f0e3c741438e508d431f3435049fd87720e9c518456d8b0615b2280d31913fa290c1fb8a0a835b06b461944ff8a02143427f900294bf352417682390181132e26584d9099a31b2265ca770996297a682c4351a212d0e5a18d049adf140490885072009140680592170a024872696c3531a5935b614392209ad73b9483d8287242534d669a83c89acf0044ac785d92b21359614d8d468f331e640f24d6384120bba6b0c43f2ab611626aec1990029021604280149ab31f749f74d559dea09cc8654c9f9db20ce4751456d8ada327a6a9ceed04e6431a6a7c27304d639ea156c4c512860ab26a6d2c105d50cde19b834906623f0a20ed02906f610724aec95d211e0a3474149e593ca398a0b0c8a902c2351e33982e894b7296c7ef91ab067644126a2c275051a3a626a1c28d050239f26a0c28d050239da1c9c3cf16460e4a600c5b7180134fe078846c83e307c4a3046d9954e567c36c4d3d89ee2d2c1b6495bab32256c2cb4d3b9a32342a69cc0b5017a009a0a1c0450286580408583e89a6f25a429b4d35936a25122b1cc410ac534ce58e8b43060227f2697c1932ba134b60c98ade94b7296c7e1834d2269296e1998335201526be4d78a5a8ac722a42ec85629a4f083c10481e49a4b0bac45482e90f761edc339810d26a92c2633982ec94eb23740a4887f021a0e4a2c5d5a9053e12022bdc3331f3107460e88b090af6162a52ed1a71d820a1c82b41d18af607445844a5b94ea296c2658a5c80f701ec58e40e181ba0382691c4d5161d150608a8540833b1ebc0ce4d21aa060f3a4a2c9450791347605685fb297d34660ef81d900e5237600788dc9a2f475490985032441324e3d696aa88af1edc22b4c1f803256425a5c6ad265d15fe91691dd09fe47aa2b2c57d0afe15945a54bd3a466478c281922487df26d41f74ae3ad6e3b4427f8ed88abf157c5e943f395c610241f98c1e8d8f1ebc64943ebab5257b41f583e90d8e3f125aecb5d1fc13456908921d0a06474a689c1af0aa52d4665e83ce96932d442b38b489a17003469e4bdf8ae215945ef4035806a3c6a649c7b50f7622aa616c3bf002925e693386d8920725e44814a2b9456324a4bcc97921060d347cc4a8987722a2256ac30d15961ed41f548c991924cca55fcad5185a0ef455f4b1583ba262242cc8592706403c2818ff09383004400e8e2d019110363b38558803f007c29a840c926b2c5449a49bd937a2704b8d8f6c99df00ac70f4ce983b219cc16047cf8a3203da395ccef28610d1e3e7872a865f33a41a3832f1f7933a67f3832d22152fbe6748bee99f319bc37342c791121e42075c2c701d603b472448e78fb6239c3544cf5851209c47444ce9827a2c52206c01f19ea33e420688ef003e33a403c843f19de0634a1888c903ae36849584d09936a506a67cc97d283533d600f8ce9026e04fc55e4cef831a) (ReplayFast.packedGroup 6 0x24438e824f087e1f6438b87550de20a3c3c5888904ca1c5c652925300c50a3e12787d90e2e1d5437586f1087e230c07b421795ba085c6418c8a842f28bc1dd8bbc812317ac048828f06d21e2c3c6824f1342016ca08853725420bc4933821708d90bc6a0885eb049e268429b8091051e0da43c5878d06ca094c12a843f123a03dc4558519053a0bc2147c5eb0b12024412789a100b65044147824d2cde0dbc377878d0f1614dc40f8635087e2474455829d05ba198c25692e08c6b274c00c94b506490a3e2f585892bda0244127832700b606f4147895306b2325c7c99045209618d49db49538122093c02d93c318d22b5c47780bb029d0a3e2f585892bda024412789a100b6504446d8b1712a60d6442c853717e20a3c731495386de1e343c5881f8a6e1c8448e80f68c6b3e4c8228505209517ae04881eb016a02f4a34824f1342016c2f5801911ae18d22f5c09103d602f4412824f1342016c3e18cc511b5024612789a100b60244a3485eb18ba329431ac8db0f8517ae57e80918122078c6d0409183c65044127805b1342162400a80908adf0384a0140918a6e11b4228809080b7016c6f986071be90be668c8796847f21fc631405babfe016c16f40cd8e3208c429b405b8f2e156caff84d1258a4f0c21d824f055250443b981bd0176078c6fa929d0bd6173c9638953165e117423384c1135e240c02d853709e61c8c6b580cd047e39942b78eec847f00b4128882711aa5b9c6b640cda10639ec6778f9880b702ec4d78903015210fc15481bd0a2214a449885212bda13e41b680ff145e033402d907f20e6420473d887b20de40ec31a842f0ca654a4121881e80b7016c7748edb1cca3a9c7768eeb0c6a00dc11f405b805a016ca3140cd935e28b45e68be117c62a9411280cc80b720d43f487cd183e488480391f322620be4476805b1209307e01686352a5247dc8fa91ef047e447a582d3c318d1254e21f80bd016a21f49628df50b9e4b1c3cb95ff2786093c597895308ce2c1415882e105ad2c1605d9411135e093c812495388ba13022eed65529cd093e2ee895328f6119405e824f016a078c4128747183e1804325862326ca26cca3492f71a6a0d8409e890d19ca4b445824ce5887e03842638c8f05ad307e09c8d34855b0ab49684953a8f6177405e824f0c0202d421f874713664b043259365181211ac1bb8c1f1ac6079a268c7af09a1093e4a985dd0f2e078ca3d80bb12224b144d992c70f6605ac9e18465282214ac23084f3098226bc97781bd029e37544e6824f0a0e47624a9c5dd278651ec4a982d70c0a1b941758dfd1a992c1646d83cf129d254e2ee879703c64b1405d947b28220b4cacf8911098626bc4818d1108c20dbc1b685b5079d17762ee860505bd1cd611880831609177616f846b1bee03cc693947b0e6a08c499987bd26b653543a9864b26ca1ecc31085dd12a6094c1e44735a8f61cd46fd862310d2192a39acdf728f610fc9e780110e6a3394311864b111212c239ad47b1a6a1cd40f5878b0f1a10fc07b85a52e12248a672cce512231f6421f89110f2133960798ce528f6504432587b30c4213e4a444dfb9bee03cc672947b282237ecaf687c10c961884a444dfba8f637ec9b28dfd8c4a21a26fdc1eb01e651ec6fc83691bf634843254dfb8ea60da26fcc78d0f161bcc2d2864a9bef4bdca3d93d1278604e402587c126ca24823e0c43f12221f02604c78d0f16187c6044df5817a4e626f9d5ff05bd37c661790c89bd73b5c6f3c273216d340e96382da983f083c0d485dc96d75cbc6818fef09263fa2581cfc1091e3efa4bbcaa705da02844bb4afd8f2e0d8c16f4165887e059492949f99d5e3a843bf8eb0918b17442e68c1f2b1d13ee21884fa8a8b15145b548a782d60052179c6b702060bca3acc9f915fa01e417f8b0283f71c2c3ac84df29f6227444f88a7118a07ec9ed4de596ee005407c40fd96ee005407e40238026008c0a44c77a16231dc85b4ccd96ee01e466642978caa0a5a480d1d7238a124c8e947b9894a240211ec23d0f71378e31a86e09bbb1b5cb2a961e97d70cec5f549f9816e27e26dac20f1b5d315e31496f518ad10462088db49b23364414682751d11337e3d78cde9bb70dd45844dd982ba49e26ead1d11ba7485424791fa966b15ac63e8b349adf11745b044ff89fe35ba6e8d64d170126fe28d89be87cb12541f280f696db2db45c24dcf83863daa6e6ce4517b63aba6e4cb7700f22a5c5cf8ba5208e2e026e2c7471a69353e28490049a6b1ecc9d84c7f9a9e59c262dcc5b099231fa2bec7dd0f210bde2be82f6978f0b8c69a4bb5acfa418a248c491178d17f62fe8bb49b87567c4bc484f9d86213c75f4dbd8eca12c2567cacf254132ae1ba8d4896bf59046558b5e899f133c61945ff8bfe4bc24e7c50b139d36ee73582871f4136e67759081050e487a6dbd1711dd60a3c90f44cf984a133c61a40a5814a11fa363c6c70a41270616989c0969b5a3c5a645ed940617b48f585f523d117b62f685ef23d936d677d827321990ade3b682b69b67178c25b4db184ce17a219cceed1cf60ce47534d9ba9e245fc140904e96af2d5c17f8b5a8fe317ec3f84d018f7a079c0d48a91077e0c925c4cd431b3529967578e8106723bfa48bc9171a010ace32a82b28f5339fc77e42b78ed217a215ac2b514ca)))) (q (q (ReplayFast.packedGroup 6 0x2bde57b824d13961224233960a9743030462f80c48cdf19bc8324af7939612242478af723a92e4e4e5848f091247525a6c60906b2570a599c5892bd91e961a681030d6e1e9257bc9cb091257fc83f4ac7808a060a4e5c9cb23fd2ab631e9484937f07844df82b0939731d423395ff139529d61a785f50d6a141c3cf8899112220ac46f8cf91159272e76f827f20ed092612488c28f73126c3dc4313827a3602153c7dd054d06c60d8831292f72b1c2d589ca928325ec2cb42cf90020b3a421c6011281008e0118a748d171d1c34546cb89522ab2058c2330161092e12586ca8f1f10fc6bf4437876210da3b6c3a91085162e3b6858a858f10fc16344c1849232da06ec6830fc61304262972101ba1ab455585192a890a9e3b1878e813f0a9c4fb809e956b1e5c9e385e0927f316c26a893e89932d3426a84c91665088624d8499090a482210fc21d043e08844f649d384762e1a4b7cc5d0c7a2ffa494d4270c5e5302427d00b203a213c24d8ff4909f119442784671cd9213e80d884f1e1e012414395fb1f45213e427901c9183182c9e4488188ca1a9a429c32707a1213e251900a8f7700f4ada477180b254eca94472baa72019403482b08cdb19fc60a804503c6060c63043bb84260e3cb96439790a6007a17dc081018a10fc04082fb03ba075c487813906ae01141cb84871bb50e5e4a68d1b1182248217dc08126110b9e0f18796846f1a241dd41898e8e1bf2040c43f05ce0d7412a835703120e5c1698081008a0bec26d8236874b4d944d98baa872f011405a8c5d196908f611e8b9315ed08f61de83a715690626173835704aa0d741938081002a4bdc3dd82d3087e01141cb823d031234cc5a1866d074a0a2476543a5874a1cac1448ec48e571df41448ec8874b4dac9e6906d074a27e48808929220d0e969b580cb05120e94427466d8f064f3418396ca872f0b9c04087bb18ba0e5a173c08125ee1eec173866d03c61e5c1e383990f062d0a336c0812d650b9e985808105ce19b438e96b303c61f0a336c2e701021c5c0228adf18c22742173c08107a21c5c37285d10b9e4bdc169843f008a2b7c0a38d992a46318453a81e303ae0774336812b0f2e2a9c17388610ee225a2040c1930e560d5c022810d05a6020437285d10642052c02280b529862f6465d472b808a22049e7813d0e5522060bf82d3087e01140c4888113a506260c480df142d220697b82d3008a22041748d4705d625bc09a93c303a122060228ba08f7722043dd804502fe2f345d0801e979b4c2c3058be497432f640c147bb91022e8435386050dca005462e87ba97430b4c6d694309103064c4a488812bc51eeeaff801e81231ebc3da87bb012108de11b89d08f071e0c8a8914b0efa453a5c3c0d701f928565c38a1b099228525c3c4cd09ae2e1a5aac04706dd2cbe8ef91ed0a0e3fca588cae127392bf65bb83d094d329a426a89b895bb17ec3734acf9b9e3fca539d5d313151a96352917118323d22259c2690bb22e2a20fc41f096526d6ac689b4945b2c4460248fd972a29c21cbc397233a095497b804b1a4a0a6411e835d048a0054539813911fa3aec51687b294e700546998eb304e6426a1cbd19d04aa4bdc0258d25053208f41ae8357048a246c5d588db072e28b68ce825525ee012c69292e506ba04e4490892b08ca27162308cf6872f00546998cf4847b46741ae803f072e08f4a1389c524f257fc7a2423d872e012c1ae92f709b6342cb4e84d111ae1e5c0a2810b0212499c1708521025616e411e43978096467426d8396942f51d499a49d3980e0a2c1448ec692ef02a416f49538de624444d044b38eba167425949458de61f645d0491f86de0d9c0228c1503c62ddcb6a489794e60ee451e418396ee06340c18c949063143c48f47c786ba051a3dfc605029a1f1c9c34493892641043df8281227d1efe2358eb1092609fc82047998e2e339a249c4930f311666122825504a60a6c2cc8cb68927450441887bf21fe124c5bb801505123ac2249c0470f7e124c12a82d306d234943df8369128a225c758494582fe4d2a44bc28921fd214e6b486a689271efc1b480472282030c60a809d2276124c89547998f324c2c88d483197b63d0240fc5432b3d1efe89a91410936446c3df8465227d1efe6ae828d1d611e668a0849b22691c9e6a290ce8d0f1f6c8ce4635816e285a2f5c7af12890d164a6971c851f368c1ea883110a610620f6caab003a1efa01fc05b051e0d1401f8b54812303dc1bc948d03d900fe01f828f0122016c3e1894f0b121e2c96392e1291a1a1c1bc4345851e0d1402d88ee895b187ca3e4345816a016c147915d112e1f0c2c48bfe83b31a9c697403f807e02ec393803f2822093c2688ce70a6e0244119879703b225b410986352d1500fe2f59411049e13446738537095a1f6c9628797051e024402d8345007d198e197827999365a1c7ec403f88da18d429092b304f228ac4428413007e548a13cd24521fa4d2c13c89ae8c6b10fc1068207042624c43cc434588a2145c4d7916b22aa45cc2818885068a5a9cae890fc8bd7504412784d119ce14dc25687db258a0a3c048805b25422b3caf6845108c6265c4d7916b22aa45cc2818885068a5744b5344ada7861e449628797051e016c4a78bad12ed0a3e048828f07310eee3b0943c85e332949298390851f) (ReplayFast.packedGroup 6 0x110443588d501fe04043bf8def038e126c193835106be124c027850f015a1abc005912f225a5514247912681ff013c015800b07be18cc1a8835f09260c9c1ca80ff02030d44369800a81ff17d428780fb020204b4220886f10164a6c42a877f274602b438594fb0b921acc44e889b109223a44f08731163e1f4415d83e1082d002e1ef863306a20d7c2498d5d009e0d74193839522123abc6c58d8d005611942308753223244942fd850f0882016443287e901fe113c288800b008e23c428a40ff8a1e170c30d86192dd202b43e287772af1002e1a88395064e013c1af849307be18cc8848d5d1d5e00ac232911908c2449402c92ed0552106c89c850f0bf6110443788650fd220b421587530c0a0d7428a81bd11e24b9c86a82410d62002c07f8105226e341c14a46b181120254060912900f2550432545158a1e00ac2fd844110de202c884929b01f604b489b80ff02d613d4996853715ce144c3d9863d00f231ba20dc50f0bf61104437885510ca1fa43c081c70a2a4e8c056812d0836170c35887d115fe113a14ac2952251203633e877f0a0e1ad46f4837f1e6e195415190d28cfb0aec16890d305463cda335cd9d1d450f7e1a883df0cd619f4aff9115093e4442369c49b220919f6252849b225d19ae89991392bfe126488c43df87be0d446ae95ff14ea445a2d6c5430912443a1efc35106be124c027850f140600e421d8d5d064e11b4418886510de21ac448880b11aa0f7c2d68517040603c4335913d1d5e09ec84c466b88762e4c335849b1d4d19ae21d849b04f60ffa2d6d137093644b21efc10520ca1b4c955929a8407341c00e887482f7143c35b8add0eea54743e2883511da1c3410d81510c3a08745f5819f0b5a10ac3088ec7040605ec1ef880d115a3282308c61d0436087441a8beb033e23b435b8103048600e4215820307be195445f8055103a1844335405580aa023c3f342038e1a10840a88103048600e4215884b109a2124475820311a64f0406886110d26193c33e4789833e1e245f48d5111fe205402a820294eb0a347514a43aace2faa520c83517d516b628785ac92c325840e381c31f1125867ae81c5235d23c688481c31e7d22b6308951290a31adc9e2482b97f64d5a40ec81d11e24f023f8c5f50bf646423c7cf63038646222a7c1a90a9e2cfc9284745838600c408186b707aa4bf4098465d8f4a47322d6c5fb02061adcabf4087810a021a2c5cecb1d7e187475040ad8fe202b220cc5ef0b15013e1ae8d5d009e39ac20c828d2031162e3c085090af91116169874488331814027835f06ba213c1a882451aba1d4c23084651fe639ac7e38fe52012121424e84991ffe3c3480a804725ce278c7dc858b01da0f541f587b313664b4455c95371b5e33221f5c079134e290451d86d71485013e1f584a906ba013c1f5849b1e090fae1f5835d009e57fc78143ebabfe0d742518fea818f07ac3cb865d1415013e027860b2479013e1f5835f06ba213c02780b706a20c9c063860525ce2c0c20c86550d6e1dfc2fa80071196237cb9b86e10d221c8c6a644199f66123c7d840c787d6011c1af835d109e013c3bf80b70bea0d4419389cb1606090c35b844505a6026c15192e5018e01e42e781bd13460f4ca5e841912c22e9c42886652bed111635b877f0bea0c9c2228fe91f6222541ea80070b5a232c46f8de32e6d1116193848f1f66195400388cb0d365cda003c82d106a1adc00343eb808e0d7c1ae884f009e1dfc1a8809d2bfe19bc22288ad0f2e20ac18c83eb14ea1a743c78079018208e49f04a759a9e3faa3c7cc2107aa1e3a456c8ad013a27362a18bfe91834b8404e80470182163c06c823b01f922b61a8866f088a57fc1af835d109e013c3bf80b7064e22b432a894707aa2304801849b1fd9230642785f5139a57f434e952b106d22b6aff8fb109363ed2415c9470f1f3edc2528fb0888b0d741a895ff1f7e126c7e1404f86ba013c2228fdd0ba623047ed437f8bea0dfc373466f85a6198467989a28ba7126c7ef444586ba12247ef404f86ba013c2e98fda809f0d74027860b1e02125c2228fdc8ba70d742548f008afb1b9c9d088f288ab3afc15d8e9a869f39ac7578eff0c3a3b5a15ac1f711664b545b740638782018a159c5d9102209a211fc2550f1d05160a78d751685013646a8906806f00dcaff8f1e806f272c7be849f1f0e00dc7c18043995e4e6400780111a1900de4e580371f1a49d40218e530c0e11741418f4d0e963d6c6ab8f3d047e2d847984037809a3c2c01b8f7d093e3e1c2fc824d13960d3c53a85070a72567c15a88ad1052209c40488d525364ab4832404d9efa127c7c389cb009a4f1c9e68caf1f06051415943138bf22264448882b11be19bc12842b39e7a3d6c11f8d6f1e6108fe2fc82b2828b17542e78f8d1efa127c7c3824d139604347ad82cd0efe15f40a280a708a905164e58f7d093e3e1c2e785d10baa0c4c1a98f5b1f1a1dfc2be810d17563e0c16e8145047e5b542cb856916ee1f6c50e423f8baa174409e8d19047e16349e1958d015e057211fd5a908f208fa0a2c9cb17563df424f8f871572148c16081450b0e50445c88b9d09be2e5a2bed27908f62ff416e95a90af615f42c385d28af715ec03c8a1497570284070847e8627043408f81492bde0f7407083129397272c247848923aa)) (q (ReplayFast.packedGroup 6 0x483caff848523d903761af8093244604bc91a849923da119406e412f86be024c0008351013a011c1ae80dd0c0a11843a992ed01e203040ed81e104e643449b2834519022ffc2a1897481e301e44d996df08de11fa06ec35f012600041469236812735741a880dd0c0a1d4c049807916ee192c9b2965f1a41024e000827301ba11941af8d5d0016013c00080930ea603c4320860500aa0d441ae82451506011c97282b7025e476487b84a5091e0f5490e9203147602742828bff0a86485a097c489093e126c8e791e721720274940872b03662ffa078c4650c0a4d941398d53093642e206ed5ff06be000414691eb0936488204ad5ff1505024e000835f01da039c7c0809308c2011c97680e52bfe0004076804f0016040c1af832723b24bbc2479203013a03040de824f01f6142c282921d242e150ca9b847d0b1a03741084093800203b41af9221011f0a340004055811e01541af91b72326126c8d5408f80020d7c02a8465051a46d202ad5ff00aa02a451640558002023c02a828d08ca46ca02ac08f1b7e370400586b7009e00040158103064e46443f8842b0a1e01548d9857d11e6187410d96e90f8a21940b8816d106a2fac2c1878880ab023c8c88f5d1b820004005804f064e18cc97390e10a1e10ac35b802b0206090c30e821b10625ba4056817110ca1f1441a805511da2fac0cf881c811f023c04a809301e257fc005804f04364622078c4b90002002c0278327024611940bd918881271a7400080ed064e013c0058001012a023c25c8093024605ec232808f0c0a07d2049c327009e002c0008095011e127c078839508c257fc0de85f50d6e00ac0818243043636ac7a881bf230a011c4f18655085a016424482a900ee461c3fb87fd0ff6027441a8093117e201c46680c111da2fac3878619025e19c403c8b77170e0f6c25f87730b722bba078c49b08ca4632047d5ff0bea002c35b804f06be0d7414a850d0a1e141c5ae808f231619548c78f510002002c121918901e2100214ac00b0002013c1938295051a463a14ac4b902f506fe7a8810121b505ee2fa86b7005602b441896e90ef21dd4432861110cd03c604e854310ea11f48c284af00b218544974095852a05ec32a81bf0bea002c35b804f000200ac08182431aba0c9cabb80f11c3e0bcc28695ff231e02548c640f1809e35740058001005605ec32a82952aee06fc2fa86b70206090c3be845d231e46341858507012b462c28b8203230e03c404a90a68617013c000802b0016357419393c506e2499c5dd429588ca18140df81f580020d441af835d048a3d4402389e30ea646241398489214e461c9b29281013a01e44d380c112de127c8c6872b0b1a06ce0d98026812b10bc04a8bc4837f002c30e804e82f7002c027861d009e0004015800b02060c9c0478131100620d45f583d32bfe3d4407f90da811f013c1af835d0a1a141caff8b5d1ea2436c8c592e5054604042e880d7137d00060058d5d009e0d7c0008eff1d92023c74e83d517d620ec43688312bfe3b5a047cd5d00023b24027835106be0d7404795ff069d023e0de81c302023952000d5ff06be35740008ecb0bea002c35b8cbf009e0d441ae8327072a3afc2c58b591062086c120886510de21ac433821d0ef220d440588d511da05ec31990f08003002c6ae804f064e000404786b70bea1dfc12081bf2bfe392c0e182d100620a3c2868e9b1da6207c24841bf864e013c047800b0d6e1dfc12080011aba06fc0de81c72bfe07d476942418072143c05641f582023a6c22a87a51d9a150c46041bf811e1dfc000800b1aba013c193861d2bfe06fc0fa8e9b08aa0f5452141f5808e0d4416982a301fe040471d83ed03c2493c06b87b70a8906fe0058d5d009e0d44769850d128e3a6c33784b6811f35741af95ff011d040602382d329d1023e76c849b1dd900066ae835106be0d740fa810502023bcc0008e57095257fc76c40019aba0d7c66c8cdb009e002c0818351064e0e54120830b107a2264a9280011d3e4b94337860b1dc6123c76c400182060c2c41b882f1076202415d865500020a5c0978131037e023c10e853c8483002c6ae835f07a60f5407f8e9e82030d741af8d5d020a002c02783270bea1dfc0188100820b57fc73141018efe17d41af8d5d06a207d4005804f064e251c37388df11c620d44368beb10620f4c08095ff1c9504066ae80ff2bfe3a6a018c03103860bca07fc44525c9002e6ae804f06a20d7c19383df001603fc4fc846509263a8c01c850f1b9a4e8c05689e30e4617240fa82a9163e123c3358691020a3a9207fc3df08ca040407f835107be181413990970ea64d92080c351001603fc2b080ff06a20c9c027835f0926440400580790d222034889867d07be269c3bf810113c64b9c86986552e6e23443ff8273212e443402c802b222203b4244807714ce443c091849f013a282c88a896f0b5a163207fc04f06a20d7c249800b07be0c9c1ca80ff048211846bc8d7b0a1e00ac2fa844110ca1fa4319910300b2112ca93867b0b86186cb74957b01590906027835106be124c287802b001617d42208865112203fc27387e907be0c9c3bf93a3015a1c8c2e485c30202549c89084a91e72278c1548b1f091e1294348911d224604164d99536820311841ef40ff8a220d441af8493009e143c015800b0bea) (q (ReplayFast.packedGroup 6 0x40a476a8e95261609c40008eba811b02346c840819b2240a414582751d76390c72d800104ae0204410841100f22ddc05d869b02862c3a046c1f5016e40a4101828b04ea3aec7218001008e20843728411034a3a142e7869b091e129439386552e6e3a346aa877f011a02746ad8e90840707d4004ce53082200244e541f5851a09cc866849b218507b635f86168393064ca9141c583ba323c170812b042905ce086804506a605ca0e0c001118a09720dfc10d247506ce3dc9201091a486a0b6cbd3066e2ad483383312222129489940e181c20db2098c1711fb605b4098817108ce3f6a0bdc66108fd05560aa8fdb02e3174c7f2415582aa05b62328fe282ab0214098c28d1cc104a621993fc81ff0cf4194833f1f2103ee61c8669186903c614c83e9041e285a070c00106d103764e591e881a31ca442740c7843e511c64c409387f628e2047cbb116ee288a015c02b0eb1023646788d5119617bc35a84fb0c721b7a044c78b0f1a086203bc5172aa501568418d6d1dd9013e6918b1a8063038491f402b92c23f9478681c92029002e0e28ef68013027464e40079b2e0f42000c03108ca024c000804f001601540158009000e00c4302835d011201e43a993651bcd00ae0048007006200ac07f80d08057000402c84470012001c0188d5d00ee05ac23291d701da1d4c6f5808f006218140498055009e0004015800b02060d7c193936500f230bc046883b101204c436b8a0914a20f3c1fc965907d50236004800701260154005804f17d60f540468cf721dd01de0498055009e0004015800b02060c9c0948803100a20d43fc8beb00ee0f5400380310002039c07690f525ce3dfa047c0ff011e002400380c7016e00c404980550016013c1ae8acf01124b9c4f190ef01661e948e68211154e11fa047c009000e031c018860501260154027800b1aba0c9c04792e701f22d0c3e093651bd5031e00480070062024c02a80010016013c1af835d064e01e4044808f25ce3dac07380c7134e299c5058b2f01e23d12068c4612381023e87783d514860aa415c89e315d102260de8acf008e4b9c4f180c121de0aa404e865c8013024c02a804f000200ac00583270a1e17ecac040078016024c35b8055009e0c9c3bf80ff0482002c02a804f0126002446f883517d60f5c476842111c620243f48327006218140478691000e000401581030486022423087530c964d9430780dd0d3a3d8c3c790bb237642c424b8129089a10b41b9817101a2221a06ed2e70d3a439a044c00911be0c9c027800b00aa024c0188605011e1a4400380010bea00ac07d86b7048619d4218846101b90026193804f0016015404980310c0a023c3488007000217d43bf802b01f618cc35b810304860e546f786e70dc2143c39187cd2bfe192c4d993650c1e188c06e87ab0112002432786950cf242ec49791ba811317d41ec86511065002606e85f50d6e090c0aa84e11072172c329800900b2090c0aa84e1107621c43f9844d2a4e0224257870b08fe372cabc41558842242206ec42d085e00260aa90e2800f1dfc2fa86b705760f5432a8beb000e20dc46f882f0dc20a5c39180090c96183c419408f812601540058327011e0aec32a800701b9023e193804f0016024c02a877f0d6e03fc120808e81ff1194018408f81fe023a0aad1bf2372207c8de40ff80624b9c4e2408f864e013c00580010056015404980fb06be43ac0478f2d1bd2125c87490e50a8603c42c785950b6e4f0c26881ec81e3150c018875306be0d740798d270a9e061c03983cf0b7203342c68a61049e269c3df408f864e013c00580010056015404980fb21d61dfc01886b70206090c1af89e30552023c28390e908c21d4c07880b521ce12244e690e481e3438c02c842d0efe181401590e701da03c403b82730246424c9b28079134e282a078c9e30552011c3fb87fb0fce23340449737018203c444a408f8bea1b9c1bf88df0c9a225444892c7013a356c29c879f21d100c6000828d011e00c207dc77f0bea14340e382f2811f0154049808f0efe002c35b804f064e0902018d5ff00aa024c04780310016013c19380fb17d620dc417877f016e290c0de810121da195414940fbabfe00c402a800b07a60f5407f90ec811f57fc049800b009e023c07d8beb107621b441840fb8016024c35b8055009e0c9c12084030c39023e04791e8811b015400583d307aa03fc87740318016024c35b8055009e0004015810304860d7c19395ff0bda00c40b681c301f647a40468745026243bc40187e902aa470421680590c2a565471388bf095e11cc93c91cc82ab013c02a81c3000200ac193800b012621441b8926704f642da046c031064e013c005800100aa024caff835f0bda03ec1ae8999165e02348e0812f1e89023619385ed02da03ec4cc8b2f011a141c8f48de11bbe070c0158103048610b402c87710fe61fac3f7883b0fda201c4768beb2b2a04a48eb871102aa0f5c25a8171103502366d2808d103e473207dc16d0386040c28780fa82db1adc01581031f163dac287841901f6110412081c110ca1dec5f48a4080630154049877f06be57fc2f6800b009e0d74193808f02da070c1688031051e125c4af9383198243b440f91ca82db1dfc35b82411ed104be28b820281bb232cb9b409599e6179a049c35f012a0d7c049922301ba) (ReplayFast.packedGroup 6 0x60c0c587870e0a123c1f5812f0da9062e2528704825f010c35f81831682150caa29537155a163428c878d1361046602180030da21afc1bf87ab088e060c23687472a621c1424786d5094a02743c3854302325512001c37f0f56000c27e8505031608ec097418b80a6060c02187850f0e0d6c0df4003800621943f4818a800716742cf823b09ca138c00185bf088108ee44987ed031711241b6846b0f25060e1ea872c83030f5c3ab412f8d72041c27541198a321e345554113818206040c586c280870f5434b872d07b2010c08986d106fe1eac2878053008a078c0c1906c8227140c1cd40438e0a1a5c08c87ab00861b44ba1889111be1ad4aff8757120e12e2021c3d907aa1cb408c87ab009216842ce859f0b36010c9cc85d50226316463c8c7109de15ba089c1190f560f641ea872d0b42167c089852318a9044e94e852306164cb41b48547022608ec65c411987b21a5c38283d50e5a04643ab83130da204bc12f848f0daa54dc2ef955b177d04be24786d50a864b8409785da862700ecba18313069612e208cc3d907aa1cb4382869702321e7401783db11161b421edc25f008e123c08086d5013a54dc060865927f9097e0de81e300a612e43bf895f0f0a306c1f6411987aa1cb412283d90d2e1c141ed805307be1b441f581bd03c2076c12f84b90efe257c3c2811908b20fb624786d487d7123c36a83e1810a15e21efd7431122237c6f784b887b70f54396808505f50f66382878706fe12943d543d7850e1e4a1eac70509520e6e3d5837f88ca119caff87930f3a0a1c3ab43738d5a2d2c3e7934486db1e742d0859f1c790da6279932d0b0e556a106c20d18ed0d7e30087470c950d762058b6515e50d465bb80792e162ddc03c83b7073e2ac21a7c0b716ad0cc675e8eb70946391a168c2d10df90c2e2de84f2842f272c90f4155a4a20b02090c43f0ce60a6c43e8072812727fc0498a24822b053c07dc21701f62ddc21f80d7002a5a2c1858121022a05544a28f60822b14ec4ce862903e2035c5bb80152d1608ec07c87dd0a261ba41698a01175e22f408a836501c21bdc37982f389820f3a0aac53b02aa49e417995ff05a600047fe42f38a7649e406b8b77002a5a2c4a2899d00f20b7c05c833105e60f3a198d6f70dee35ca179c2f30dee1bbc26042f3adea1e5c5e4969d0341055606b8b77002a5a2c4a28d8482430c2c10b812102aa2a9c3478b77002a37942618cf105a6567c61487630b8a0f420aac0d70d1e50ac5538b77002a508cb4580791bca130c67882d32b3e1d8c2e28b1707a231ec691855c82432ddc00a807904b624fc10b8b77002a03ec12d80d72d1601e4198812105e62ce44928bd682432ddc0a38b3717aa0484203815486632b64550892515010ca656c854d166d0c2e07d821701ae2ddc00a968b13a601e41798adb076e3212179c2ff01f5085e07d8079016e0bfc5c640b181624d220cfc08528e503ee07d8b77033e0bcc0a38b0b010a30dc5bb821700f230d41e8863b1cbe3f54139827f1f4a2d1c7c942f3816e50745bc419f833e02dc5bc419f8a5e01e461a8c330fa6035c5de8b7715824c8c5928b0b010a03e4a0b80a909aa171cb3f8c39033e4ca460640fb85e630dc29780b705e630dc61980d716f24c8c59280fb0d1e2a9ca168291181a251495f8c3881f70bcc61b80d716f24c8c4a28c2500f230d40428b77158230cc1148aed01f6239405b8b79132e165c6a1828d0516000475c42f38e460c9c5bb8085061630c458b82f304b630ca179cb77158201e461a87cd0c760e6c22385ab29820bca185c723064e2ddcb608b170a460bce03c8c350c76309433c87cd131e26345bb8ac1099e30cc11493812ab217742fa88b511d61cc438387090cd2199498742d19a6a1f6c605400b9cd6002c72a420d841a127425490c4841b3ca424d8f24830b08340c2883e84e309c474742bb83ae2a6c0ee8056857346948cd8489235d0ade1718626852b003cb01428f87ea0a3a149c2fd05fe288403c8ba6851f1d645c78b6c84af02ec147825705260a5212bc28f017602cc169825304aa091415b82b90ed2095a15ccb770572035c3928d0b21650ae65bb824505720384376825685730d64a9795ff13750ade000871716920a5e131890c852b14bc2cb4293851e00044a9428f848a0954169800104a602cc5bb88db10fe334412bc8c327f9090e5b984030cbd090614482711cb507d600781f4843f1bbc37b85e88437051c09842198462261a0fac01d1ac9072e37986eb0de213041e340718242501c92581f700e24a1c0e541439f3e39a208bcb1d09b21402046c52b09ed00260048015033200242338143022e07d413890b5011a12a479341f582860234b514117a4fa45fa046c00918ce01040a1801516ee10fc0b582fb011a09c48ad8fd522fe2e6433b807d022e123ca8c916523021164287834d2aad045e1938fd522b610fc0b5807d17ee123c8ba9165013a116443e8119022e12941b4840f0a5655148bc408d828642d404690cc8287002400a8199001209d414590a308ce4274046c49b0bf9020611888ba801307d4004814309524c42004c143205202340fa8009051609d40408ebb1c86143c02381a50e4d002600481f583ea050e814814305120a341398ebb040642d20a1d02902860a2c13a8ebb1d16080e000930a8287))))) (q (q (q (ReplayFast.packedGroup 6 0x32450f822f051f377431a414d85f211ac614919d19961a1c4be958505f210fc05b8d690c0a05349768ef910e6278c1cb800d001e18949c388ef15f627545658c2711922c4c147879b0c690be6353919c8483090472f82731f490bae57b94f484331adc19d96e8828715dc0a141418d4e014621f8065072a0054232801f0282192446d871d05d6014412a825304c6320448a815f061e0862028c3950c921c7417588db0282005423280511b2a0d92175c649194d0506324871d11b6050465342a598ba0b7a0a9c1532c39097e3c5878d01ed08ee18a80e0846f0b5c1f280e08443098c5a4421d80024c2210ccc3b01c100ae05b82df03d600aa089c04502265aca0fdc4a5093641f2016c02d2dc9014605e8050836706cc48041f7871201ca0e7c1cd161e0c0417f8092839b50cc8ce41cba4ea0044aa9419f887e230a032c065033e467434392b08007000c0fd41c5844206ca0dec097019d05b637786f711c10546339807280cb01940a8803f04620b7c05e81bd104a07340b68dc7124106f621f806505be02f40a8803f18be21f416b824f033901960a8803f0462019421f860925ee24d49ad9519008258643778533297a2ffc4618919046e16044e08dc70bd20224454415182a200040328609037a1e2c3c6843f25f21b9416d8d270396071437f8d57291a2f1c30f41cb8bb202244c24151849e054400441c58cb60caa0a8c1bd05be078405e82d718be01940cf80890e5605420dec065037a07140e781cd07a2071403281bd039e07340e582d6839b0b7c05e82d7049e016c0e6882518d2067c21f941104622f6443e823903ce08640d7806100da567c26389af2c15073e30492f90dca07aa0e2c1bd02db093c4128c6900b601940cf9411296a0baca1382ef248e08e416981c52bd626bc5be81b302da157c8e941cd816a334c25341bfa0ce2dac1a485e0837b019437786f706c208e44c2800105be02f4032836106ee08e416b86f70dde10fc0de8219053a36c20dec6f70de61bbc179418b926627420bccaa710b9054617082be81930bf450d409f951a14d45d440658192019404f803f078e0f442588179049e1d943af879727862c140cf843f2822054405a80bd03b6078443f807301c626bc0c582eb1a3e296c688415180b605420bcc4d10f2e0b9c0ef82df05b6012c463815985c2008a04fc09f027604d433993c305f20564381409f80b61e5c9e1809f02a3349c16d8bad24ee26b204fc09f27861e5c1278b0500ca067ca0880bd03b6061c0a8882102f2038c17589af0382296a0bcc065033e093c5828d1082a3027c3cb81db030e093c0c582d6813f4b14268824f160a01940cf941119ce10fc49a8463013e1b644d7409f9a2232341d996a680cb10fc032809f019200fc09e82312d5e2fbc9ad94d504a62a72064c151160a03220a8c9a70193067c8ce409f9be20194000819f05be4672032c19f02a2019406482e701c21e5c0f081790fb6067c9e184d103a62c1424a8259049e027c6c3417985ce03843cb81e103b603240008065033e467402d824f05ae59bc0bc81bd09621d940c58b8a837b03243cb819f0002467416b824f016a10fc591819d8562062e170800882f3176418b886902420f3a064c2e7033e0dbc9e182a305da0dbcaff80e10f2e2ccc2c4819f05464f0c03294110426025c583824f160a26841758bff12f226bc0a78c8d1a2e104c4e3895880cb10fc064817903160194070830f0ce5019604b81e315360674032890c8317032421f890f07820efc0bc80c9012e0824107843f282203840f3830f0b12009c03385b482f3067c0a8c0bd11ce4672064c18b019201145aa40c9887e05e40c581bf282206f40a881670f2e078c48f80e10a6e03243028387015d06fe01f80bd037b056c10c418b85ce03841be815082f3058c0a8c2b10f2d04b61ca8375016e0544096817914363ab40a98a190e42284c7d58c13142228842d1919c82f305e40c18079025a05ac1ca80b707a205fc756896302a614a45bd417980f204b4091821d02a206f41ca80b7078205fc75685750b5e07dc45a88b3101e4b540bc81cf031623ec6e882ff051a37745c2418b825a0e5403c815102fe3ab40fb821d0aea048c1e085af11664b540e7865704ca0e0c676818b037e1e5a0bfc0b702fd06fe2ad8151025a30b4091821d072a3ab42d781f711664b5494381cc831710fc091816b037a0e541ba86cf19c61bbc37b85e911120a9407b93310e2a2c043c685dd0aea1a6c80a418380f20d3a096c151016e04b42ba8181072a27a41df8a13141a101c9fa4151872a0dd405b8151025a088c2ba818113d2283c8ce8a1318261f5c9fa8407052616cc50687db116a0f1435588eb2472287a0c0c0b700f22ddca2f8a9682a302dc1ca8151143601e40bfcb9f05fe2dfa0a8c0b71d5a0544507807928b62d9a096ca1b16ee2a52029c3bb05d9010e300899e8007010c23080030d01010e0c581810736062c00180430f2606fc096868100a605fc36886bf0a2e551436a848f0e0904b60c581bf0f26060c3ad84b90f0e04b402941bfa5ee010a096c5f102ea0cfc28581c70259062e3ce800308c61a020c1c0430e9e060a0bfc5052e7a23ca097cb7702fd04668368b770cfd000e1bf800303061eac36881190b9e1c1424786d5094a54dc3c3411980061b441bf87ab0232) (ReplayFast.packedGroup 6 0x26d21cdc60118110606000818082cb084c0b243978d0a32a21c4c5d908a50e1e5bb8c16870b081c1098a9086ff2a9c6e1942680ff4fccb83871f0e3601fa15ac5751d5a0ad42d7437d8aca2cd459e437788a20daa1b6cccd135d0dae470846e86d3175c4d8840c86bb0eb4ac9409998461a9a04bc0852d922a4c04b8099132105c61a1833d02e108aeaf08cfd154a0ebc57a422584560894564433f80960cfa1adc38105c201ca1a7c21313ad0d063308f44867f011416f40358c821f7a019c035007600cc7b14035806a418a196c06d13350c6e26a921a862f3af475a831589363ada058c73301610c2e3d386a085d72d7c78942e596c20aba168caaf0df90ab61e18014852704c487d8343065a40e20f2c04b03c9090e232960a846f064c1b0814700ca55ba0f2c001039102260448b20835302149a54189832634da0c0c2630b31059e1a0833f109d057e1078673081e060207ac24306b9018e03181630f9201a645e924080bf0064b8e402780d25c741c2815f02ce079407a82370352009c0c492810c4a18cc3258bdd0f66181455480fb06d62f5c5508a2917a2017c517423780d218941348167292614da07ac6490352009c034862504d20e140708247040e084c034807108d61894134815f01ea062468841a988ca01a4b8e81a90c021d1c3429364835308dc1498385004e4a041b281a8852718043a0815f00e2084c9b28c8127c2003c023829d05862b9211bc38901ee1894123860111121a2a013c0692502009c109820727c2121c0a4c46511dd009e0138109808a012c0a84027a50201a40f281090c4a09a41c28247004e08dc1d2874702920a4c14d8c6105b50a4e4398366846f1814038829b18c20b620f2c625184d07664c18b0b0606276a0c4c62500d209a41c28327250207649e8818924890766312806904d20e1419392810cc606a43428dc483531894123884305a106263128c27028e01940c4419d833e0bb20acd2df046a18f497081e482a30b7c0384037894600da0a7c0ab08ce03e209cc5531926154206fc7ad0b7502ae2338030809315446988d4a806357fc01884651abd00c6018825b0062037c024806f0b2d01260188049015649d45bb876302724f0c1494139809200c4055876300ca48f42e7941724ea080c5bb845d0c5211bc4b492d1079e1564b4e8c5681bf012493a879701be080c232843b14c6350c5b1897081bf01bc01840ab80621174232804924ea080c06f8139170e08cc2ed92e101561e5c0f941398b1e01942c640df93a600c2055cd4305d501be05d807080ab272c91840318406012493a846508ba0c5413a923d0ba21a9c02a81930a6208c44c482d7033a08c4032843f03ce08e44a181a91a0200c421a80e1135e15c44f54055840609d418a804924ea119422e81510a5214bc39f875100aa075c0ee8b1500e60b5c037813902b20f1a037c8af01bd0156353923d0ba2173c1018275009202ac4c482d700aa083c0ed81a900dd0156353806500e6076452e8903029e2d0c688805505ca1dfc69e90090a0e4852055c6a7247a17442e785cd040609d4032804904120784038806f00320764481830b078202aa037c2d700ca10fc9968d39055a01bc9638031135e0b8c27f8903046e22120a8c465040609d418a804924ea0f440a882ab0011037e21f86c3004e037c037415183ae077409c8150862b119491e85cd298a0022189d4dd2b710ab66988d130f6e0ab2185c5711456333a17cc3490696213a149ccfb07a10a3e47a82ee825b27f4096427580922e82117c4f701c108761108bca8037006c56984cd13e9071e00093ce83070c6c18b83c883030c5c070417f80020b7a096ca51073e28da07ecf051fd612a480440c99f9e03f47e6846501fa03247e640fd89363f5a072c1f51939032606484671cbd03267ea82872bfe3e4a058c147109d027e36e884e80e302dc064807916ee00540c080b104ea05fc04f8b81076e01c45b894730eb23eac07d4071816e01c4a39875880e31f5c03c80b700e2586c5ad892d174d027e17f80b1016e027c2978b7e813f02dc05880c916ee005467683751bca597c072809f05122a3c40096950e2e1d3455940e5819237940588b77002a33b426a821d25ce1d4c61440b1819201e413a817f0162135405b80c916ee005403c94730eb209d40bf81810452195c1308b81174a1f440728b670cce0e843b688b5038e4e32072c0c900f202dc13a817f16ee2bec00a94730eb22e04b0d8ba7174a1f440c0807116b6379405494170cae33b417080fd087e0994072822f21be18dc2e786610ab6155c5cd40b1819201e413a80b716ee2bec0c0828f016237245c08ba50fa22e1c072c0b700f22e0410282330eb2374438a80712c26060a058c29306ea032403c8181051e52cc13a817f045202dc5bb8afb0cae33b4170801501ca10fc17f863b2bbe2dec05887591bca0874973812d185108760648de516ee0054b05821d24b106060c080c8851f032403c827502fe195c13080b7051e0a4cade945a852702dca70428f816e2d9c3098ba4825b04b407d427593a60322117cb77002a3794a0b96131345089eaef827529fd03268ce80b70192332c3f18a15233a053616186a6819346741ba814d044e05341ca82f90c66467405b8ccb0d0e1f8c0648b83170a284c5bf822d051d032605b82fd0526)) (q (ReplayFast.packedGroup 6 0x98c12c858d25c2093c20a82e50af5098e00381c10b2e51ec0cb420d800e065c0e0820d04b251ec2cb4259800e49e43a385892ac64b4416d8070841b001c0cb81c108d611942c6858f08f64b8423e824f04b24b0c00b84150df60a0c13688ef127608320d9c0650b1d001e0e0826308ca1d1c1778007111e0b0cab182d4800f119444780710366070421f846b08ca055400387c283671d1c13181c10d0a54e4aad846108ca5304381804700860b5c3e19279112e06ca177c43f05de23dc54c42ef8382098c23084650e8e26cc44794c105ab26bc96881b2838310fc3a3860105aa07043ee85bb041224dc9b292c105dd0b562db92b1032d098e1318079032e35640e04279a4ae3baa131cb7700f2118423287470c024d9496089b3032e11bc44792d104c60f441aa8b5084c7071403c8b770f8629a448041c18e8e18040e086f90fc61a1430f4247848e189409d88892192091c312813b111212c49b2425ba4f20d1209dc2630f2e13449e186050b9e189412782df05ae317c235827906ce038409d81190cfe096ca0b858f0ec615641958dd884f3181416f93c312a2317c131824f04f2181416a94311a090b563238afc84f3173c30282df04c61e5c268860304f25c74678872b05aa2ddc1cc894e84f317442e78247071e4e3c013893d0e39098e26893c30746180c30285d1049e38cc13c895105be317c13183c506464a94af7955b16ee191c38e8ad702290f16b7a833f11ad0e8e3029432874325cc176412b828e0634095439d8c4a309c0288026872728b4963816486fb051c4ed80c885d7048c09840b185d602c201ac43f00690d7e0c383ce868b26bc0d9432f951229fa187cf3b17b644ca17bc29915a90b9e38986cc852f003400b829682370c3c08d42cb86f21be215cc2990a8107ce4d682d883a356641d0858c832f18046e28df90381060e26c94ba827700041c382de819b5824021c0710086000410180990093271416d4043887e01c416b829d006a11ac3228641000e1a144fb875328f6119423088a10086033402482ab032e0b54958945912fa1a1421f813b001a0acc4a081d10bc104ee16f807919290336230833f032625ac4aa969d062501264be8685087e298c4a083a280871184450800708ca01e421f807105ae0a7401a82df256230bc235868513ee1d4c05e805705aa010c9448abd02be060c2f5404385c20aac158852b281e033418c8a5500922ed2003d47b0ea6010c0008006808751ec3a98007087e01c416b829d006a0b7ca3d868508d618044fb836105ce010c6fa8a6b258e169a024c27f1b65010e1ca807128f61d4c34289f7059601e421f864100860b7c16b836105ce0a7401a86bf0f5a11ac07886cf0c6601240f9813b234a46bc24d918d1a960ae20f9d47b29990126a54813105ee07cc1e28049139d0bde82c827f1d890b9e21f829d006a0afc2cb413b8a021b04a54822d02750afe05e815f0561010e4ef80430002324209dc13b0e5d0aee72c850f1d0509e6631831e84df0c9c23a41e398fa0df20e0c74716420d7a0d6c6b7066a1dfc56e41ab800207040068d66831f0b64038418990b226941378fa682d309e4197416589e210048cf8485232105561ca8141027b048449a408384aa254c9b2408180e2020c5bb85310102053451e408181060204353846b00ca10fc05a80bd10fa048411885310336071c5768c7f13d6076c16b835b0689020e2988b77172a3122040c531027a2f04040815506aa020a0aac12101e61cd499940818a620484079813d17820554999836f008201f4040415582420bd4298813d178207ac2ad8231274e0efc29881af0a5606b2041c1211a4e14c409e8bc105ea06ac0d781eb0ab608c49d3852b035a0efc4b389d526ea020c03e862d057d04f6032812105ea06bc0f5855b046253549d385311866313436e83f3064e31146088121027a14b40d68c3d09ea4ce426f95d3235904f66198c4d0dba0c9c3ae8c4b0dfa0e749928bf311fe215c47c853f187a1374a6e845d26ad030e14682811d0101ce4d983ee80df5af41ec40578242015c1e8812100de3184655406f80ae01cc090853703c607742dd87af008a34b421f81d7153625341c9405780de14bc0eb81dd0e96030c05a82e7008a34b4039843f03c6048409e82bb00ae548c46380e32d3621844cd8189275a4c1209ec1d703ba063c3a9810f815611b2061c12100e601145d180c3162a0f040b4407383c6075c0ee807302ca25b2039c2fb008a34b40328237021e10fc0f181d703ba0484291852902aa243c03988770a3e146c04d8ce101564f8409e415596620f2a09ec9af20620bdc68a8d9e821f02ec17d81dd03ae10fc4988073024201142948d2d05ae043c09e8721121e0f2a087c1dd03ae10fc4988073008a043c339413d8a5207740eb843f126201cc05a81210a420b8415d8c1d079904ee9b785b08243048409e813585ae01c2090c13d00e204d409d82310242075c16f413d826a04ec674813b027a09742e78b7705f64c2c09a843f094e2eac0aa43db94f64f4400443d997860fe45db43d7887e18fa1eac72921050f1607d8d82878700346364185840e061213cc16704f105961038164871317341c4403b810a2062016c03b00590eee1588d00875f4ff452f43ad883a357a1d2c9930749000e2b38002874334a42b6439f887e) (q (ReplayFast.packedGroup 6 0x128c724419baa3e066a0f2c235035e161c0f294ad03cd07960f481e71b8e085417841ad9e123d2c0ba8e50835733741b741a9810a043a0cec51d17d9063e07e850f1505020e041807082d715241bc415588ca119c73a812f851a0554233812e82ab3b1c0aa827f20b50556aff812fa366469c24d918e823746cc0558037234d026653980fe80c334ac281850f20050126b6c80490d4e30bc4be80511851012601c824308761a9c03880490c0a0b4c04c804700020184070801f0c4a1a1412582ed16120e5c107821302350186353807905f60122028c7d5008500ee09781dd03ae00ea024c04900e10136575832e809311940244039800e1a9a017d2af01a6209c2e4804c800b00bca608071000a095c21d81f2805f001478d846304fe393a002c0051efa0a2c1468f491aba393a002c00504ae00bc0e3800f087632747a2400584ae00bc4a48f05000e3e0428781c7001a00140d5971d1e760dc435b833b2ac100be302802f00720a4c9f68d690352018421482b313e206040ce40399e4a00e42358e4e807309dc7a4402f9e9211ac727802f04ee3c92017c87301064f4401782571e92001c7c085091ef610ec3d18f5508d618141228f7f0efe00e45a389a70d0a0dcc2db81550b2d00e6312874d10d20dcc3428b42805f001c7c0825708d6393c01793d11eaa0d5c79d8a5904ae06b47bf4005831e014400082190e4605ac01c823704ae10ec0f287a3079a0dc47c08f7f19863cec7aa8335000901460f68f49031e00e402582190e4605ac12b843b25ee3e040f787a30dae4f44302969d06ae019402883a5047907b610c8f49076a0ea401c818f04ae4bdc7c081ef27a20d5c7aa8f3b1efe001600281ac80733c140c788a71c9e05d47a481ed00723cec0d582731e4900e612b8f810a1e0864391816b1c9e05d47a4818f00020f341b88039135623b20f6c18f114e393c0ba8f490002086439182570c12295c0f68d5701063de47aa8f3b0a0a0ccc3a4418f9e36229c0c780071b1d063e7c08f1b04ae10ec7aa95ab0696510c4478f450f46207c0c7424f801e005c0434219914e054412b8e4f005e10ec13c8f8105263dfc1278f7d04323c140f28f790f461ad468e877f1ea9086612b82191e7609ec0d58f24849f0a4c00082791f0225243a98f05049e28ba149ce4f05123d2213cc0071c9e0a347be425784ae084478d4257abfe3d8a127c34d1ea90846126815082e7016428291a2827304e4a9885252aa503fe14980ff01920d241999036825311b429a801482331d4c0664107905604c2069c2cd0efe093a056c26b0166357413980ac81674efc06440ad857639da041c085010602b473d8de50172090c21d81071d6e0bbc12b93ce815b02b46f28083016602e415480d3023249d402c411981060214056824d0bc609e440f82d681a7021477680ab00b209e443181191cc902b604280831bca02ec1548ee5015a034c081c0ab00b1034e776824d16ee140c43194431cca0c9cb5a8338815b093404280072c15020e08180d31bca053c0598083015a016403c8753136609fc8408bb51ab607ea056c0d3010a30a2041c0d3010a30a408187530206001c0698083029e01640178b7707a20c9c13f9081210641ec39e86690159040e06980852c15034e041814f1bca034c0838c890176496412b842316ee5482069cde50172071c169814f01660a24094894e8107053c6f280bb0172021403c80d318520bbc081828905a64f3c5a38c6b0f86020c297858f2b522c72069c0d300f2053c02c8de5010a09fc083960b1f322ed48408211000e07ec96390832a6e14e4418907b10ca22443cf4107817202145bb82d30002071c236800907a214a462040d3829e01640178de5016602ec0428b770746505c13f87c700b201e4b058bb52102084400385f703f64b1c06981190a7205cc83d873d10f640ec08384e908810e8e03c814f1bca02ec0428b77282e30a4177810305120b4c98992f70c0a4d9448883e9163a31aa194c5d90c4a570212cd18322be123c8b4423f828e032412c83288363216c14c943301721da40d8823e868b1a3ca16432b992e0d8c2f643239b764062061c0c329e9090e02c824308ce080c23282ef85de0a241458ee885df3adc146916e8597502490f424380b2090c02c846904e3357439c410398ca0a2413840e7a60a0b2a045c33f1265016602c846123aa0164231828d1d9d01661d180591aba3b3a02cc2ef237601641a283a3000210b419193cf18462524003800d00523d8c7f591d901ce0f144898273216206acb8e91110656040c41d87f3011633dc87343c5800e47644a48feb069a46221d1d155078a0e8a1e5c29b15c90f168aa828b08d647521d1c2891d9d0d16831834504fa45521c7c121158d0d166ae8ecf04fe418a195c37106f623b488843238646418c5bb801504fe3b3a191c071010a03e405c8ecf051245540e382ef851a475216ac00706dd060e0c1822a85070a0c25184a122f50a0e7a7849f1e95094683a908b092e3c7204fc125013d00b60168250815b1ad4056426384ea0b7a105c90b04150966a4d8123024a2c32127c5f90809083600083d083a31b1c29b40df841e082406f8554838336d46644197858204dc0dd405392fa014a003c461298208340e08197000d070600381c10c021d1ca3d81d0841b001c0e08461041a) (ReplayFast.packedGroup 6 0xbcc40b42cfa8d21bdc3778249018a54d4a3d82cf04b613041bf40bf8de61bbc37b87950fba096ca1384c1017d0b3e16780f6869714acab841c1869609e467f402b887e0702009c02b0025060e0158182805300ac01442638056098a1bec02b1741082e21f820a86ef00ac4c0437580563eb212dc02b04b501ce21f8072843f10fc10f4275805609d21b9c02b15f1076601581d8822700ac08941cf8056073a0e6c02b0399024e0158092827b10fc09e4185805606120b6c43f02d9006e015801a822f00ac08b4371887e21e2063c02b018d0db60158896828b00ac0a241b5887e06d21b5c02b0e55024621f809086d300ac5a1435d805619b217dc02b05f50d4601587ba869700ac47e4345887e0e6a19dc43f17f10ce6015897a866b00ac52a433380562c1a197c02b14650c6e0158a1c861f00ac5ef43078056132a178c02b19290b460158a2a859f10fc22b42cd805634ca096c02b02590b1621f8bee857700ac25542b3887e3422151c02b13e505be015816e852700ac4d742838056289a13cc02b172909de21f88aa84af00ac1514251887e0b12123c02b0c6108fe0158982847b10fc4a5423380564a8a115c02b060d086e0158c8c819700ac06542198056344210ac02b0fe9081e21f8766836f10fc0db41eb887e24520f1c02b2ae90756015953883a300acaad41cb8056328a0d8c43f10fd06b621f887c818300ac06040c5805603120d5c02b13e906a60158a1282d700ac51f4163805628e20a7c02b148904e60158a46825f00ac5364111805629c207dc02b149d03e601589fa81e700ac51840df805627fa06cc02b140d035e0158a04817700ac51a40b9805629e2042c02b13d9020e0158a4880f700ac52640798056294202ac02b14a5013e525802b93a600aa011c717004500ae04280f9005608cc05d805480572ddc015804f07a201e40d8807080f300ac5bb804f079e035c10683d11bca020c042807b00f2030c24d80ab1a8101e6015837b010a597c21f8079000e01cc09d80b880f701ec06f846501b1037e042806881b300ac5bb804f041a021403d94f913a601e43f28083000e03642b4849b2319035e06b8085282e597c0158b77009e0f441e78de500120b3c4ce84652c4a039403d8164817301e44d989a30a75013e0158753009d01ee4e9808300f201ea027c02b01be00ac3a9807100562ddc1e389d3010601e4004837b01e2013c64480b881bf37941e0800924ce06a202ac083010a015206cc9d314c500de34c803681732ddc03c89db043501a609781ec80ab597ca0b80b7197215ea015c07113a6020c5bb8079005601546f280bb00d20b4c05c837d09aa0754b2e40b993a62a9c0418b7700f2245c1ae8ad080d301a44e98083010a2ddc6668d77051209f4740849b08be39da034cde5017600ac4e9808300f2053c4a782d718d649e41a2807a80c718143254055810a03e4031806924f20154055894e80d301540158de50176274c041807901561f0c2c995a90171018e04280f90156274c015805500c601a205cc07b18d501a62cb87c280c7021405d888c80ab021403480df01e6015440980d900c603ec26184bb01f2352405c822080ab274c02a40fb86d611bc37a892a81e7274c666808281bf274c0418ccd00aa204c06c86470c86021403184c3269e0ddc620836a81b333441038b8680ab020c5bb8a9f09aa0d42015c0550056254c034c9d301062ddc03c8a688057274c0418b7700f200ac55184d5045500ae5bb87d913a6020c1cc8ccd0e2e595c01580d90712130c4d88923048e1d5202ac0550c52254c5bb89d3007e020c03c80fb0a6e303c56884c9024603240348085000e0d8c6af406996ee00fc03495ff035501a65bb803f11de02e4b7b82d30a7501565bb803f13a6020c03c823f09aa0df2015d657010a0e341c88163022201a2014cd611829002e05595ff05be002a009c9f50246281a005c6070016004c2cb852f0b6e00a2009c607002614bc05593c70dfa57fc168817f0016004c2db86070a5e00a61ba89948027002c93a8013001e57fc05580070c0e117421d858d2b3200a439b87430a521d2c0e5836900aa1bb41eb802b165a1a941b68257042e0a144514055805214a40e58743001656642c692750026003c303870115c2187c219840c805711fc470816a8053002c93a8013001e0034055845d278e256c07981ac801702ac9e381eb0156001c303951f01be00a429785350e9604e40058218805310ec12180df1642558c303953124ea004c00795ff0156001ca8f845d00560b945b0848108fe0b741f3820f252e00a49a18a1c8057094402a8b53050e3bda014c0df0a5e2c843038b132ac654c493a80290026004400795ff0156001c22e93c7040a083c2dd87b1098a11fc4bf825100aa06ec2f983d303a22d4c01541d1a91646941878823242106b630395312ac6074209cc607278e02aca8f81ad03d6037e93a80130022003c22e860714c6078c29781392a62558c590847f01be0f9c262820516e906b60d6821513ba128c80a81751ded086610c8a8500f2012426b89e680172eccaff93c70b2e08f400542458912125c12b423d999e128c53b421995162a1c54286690635002e005908b050e48c210ac28322d907ce0258357023f047c0908ade83df001c07041ed83da3afc760849b1d9107b67648ec10156)))) (q (q (ReplayFast.packedGroup 6 0xf1c0658d5d0e961d4c05780710126042417d81c9028e008c46e81b105b60b8468c857f051a2b8a049d5850432049404f813106d201946de809281cf002c3a58753015e561403880e7021a0f04a1982df00ae0b5c070952f0a52045408f818903c20dac17084b2821b14d4073958500161d2c065821900ca0da40388115013e015c16f40f9821203d61be82de81cf002c3a980af0012039c1e092670251039e0058d5d01ce02bc3a98d412b0a04545e7850f028502be0059585040602bc15683c1043203d43a9874b179e0eb207ac00b015e56141e08219055a080c0328369022a1b74073c7530e962572057c00b0a6a0f1c0058071015605fa005c00b01f201c4086837905c602bc97b82d6815f002c07c87370e8607f41bc8689047a561410c85350196045409281548017043405780f900e2002c0788b4d2865002e0c680f901ea02bc0bd818b0dea1af43db80e7065a002a0c6c0f501f202bc0bd818b0ed608f4317800b801604a20c5c6bd0f5a2c44380832d0c0e04a20bdc0af01f21af407a853500e22a9c14e8929047a5c0c6bb40af81ea1ed429a958500ca02bc0a380cb043207640aac3b1019103e629a80f901ea24ac038810d02aa0954129817b0316516403880f501f2055412a892b021a094c0bd818b0fc25614933801513420da4034818d05fe0bf41fc816a831b5304ac982ee831724ac0d389d9053a09420bdc221003a33120aac0f51aed022e1b3808b06dd043607a800881f303d4004810d00e203d4ac2879906d224ac38b829701f214d4ac2821902f6032a086c0f5125601c40c5810d05da5cb42e6947705ad04360c5810d02420e64ac2806506d203d41708d7728ee17343c182692b9e34ea086c07101ea069c495818b021204340aa92672b0a086493882e704de4c2c094410d990e0a6494c8b09036a04341f8418b81ea24ac0d3807103160a64a15820f2e5a0fc42e685d90642004412e85351aed062eac2821902d2055618e831f0032568207ad5850a6a00540c580f502aa051c0ec8240831714d4003958500ca0da40aa80f52b0a032c00a821907b605ee04f811482ab561403880f5043205540e68c5f05ae0adc137898b248a331c3898109052e24ca0aac0f52b0a0864038862518464f4430282db053a0adc1718cad02d21b2439d40f580e204dc07a829b053a0b4c0aa818124ce1194a608ae482ab509c038813701ea0a74169829b08ca2b9207ac071026e09540aa825305b6057c07a819f1a92087207ac071026e0954129958502aa057c16d89530c861bb411d80e108ca092c29a83112b9e14a408a811f15ae041c15f80f482bf0ba4454815d8426057a0aac2fb05b504de16a810900e20b7c09b82a506f904de2358a7a823f211408a411b80c20162068c0d101060bfc09740d185fa0c0461f4093961e0c0417f80928113484c34d921480bf431c2878fa8804f009c83f403581a20322013c3d52091007e353846508d6007c320852b0112046c134801700be009c230814d12fa0e5c290811f09da00d414e8070823f120c4a7411b88ca148c003846100a614a40a68049066a26dc66b894e81670c5c076824704fe02ca044c5230a5205341b68048810f00f40434051800e1914320875300a6022408c811b0a6e146407095ed040e014208dc1190112001c0298523045d03a67a29545111d02263a980cd0d0a022206bcb190936122485740898ea60f3c23088830625014e02980891292054402b81d127fd02262358465003e03a4044897d01ad02260298465011103a6232805301d2022207cc33f0e0600740c540e988d6119400f8641008a4ac43d787b103aa09a46a4818a81af011431281dd03ae0e744d486c3129a062a029c0d7032606342358465003e0484084805281af001c232846b0242064c29a838f0a620b0c00f813f026e22bc16080d70092239c2cb837714c60db48a540d78372074c2c8888e80a718942d4811f0d0a0b8402940898c9201c4044868319d50226038888f1e8a022435487af0fc6057467540898a86560cad785df0a362ae46ad8af11a320b0426d405b8c762782007c60701561194a8f95ff001e016c78f827f1ca5016e05586072a3e57fc007828d05023902007d275001e57fc303951f08ba02ac9e384a3011202dc0f68e6b00b6070c3ac848b05ba53040bd8ee08113022425195ff050e035a044c4a32bfe181ca8f800b08ca02ac9e3811b1df640646eb908d01d2070c02d834901f21d64250848b0dde1bcc16e8e9724624834044934e81af03a493a800f2a6a082c005846508ba4f1c0aa82e51656016c3ac82dd0942567c84585850f1a035c35184d501b1016e005845d278e504402d8d2706364d0c2bd420b834210eca9a8a7d158a128c1228f18834333545da4091a58e4b842eb85cf291a2d14048820a81ef049c09840bf817e001c37980f70a6e0efc0cc81a124ce043a0d0c00100ca031416b80bf03a2554c07b95350dde1bdca3d81a1041e26120d0cc8f00ca0684a13825a81ef1bbc37b819f0a260004a0880c505ae317c0e881d50fba1bcc37b8007001224ec07b89ef0eca09940dd82e106bd02fe032834b0002031405f82d6849344cc90a908121ea5be48d440bf818a0d2c37786f7049202fc3c5878d053a09da05fc0c5069654d41aa86f30dde1bdc003947b017e1eb43b182cf0a4e) (q (ReplayFast.packedGroup 6 0x1b8c6ae8026805f00bc03780710552218c82b402f909e402421d806f2cf603f425297191f324014481813101a600bc326953700c101be21d80952cf601bc07e40958876014c2878a832446008c1a880a480df008c1a84013991207b4098805301da004a028c1c700a200e402982eb019501ae235804a80cf01940e040419a82142c5c4403380460b6a018c01d0f161e3421c845b08ba019c0358f4505620752015cb1901ae0ffa00ec78d01a24b34003801d2a6a0f8423680070f1a0344966801d01b2002c015948d25a20f8404e822b0a96028421984bd04be4b340e880c50a3a14dc0c38957035a4ca404c401d80e21e343c580a101a24b34015801d05be10cc018401d803a11e40539589052a574c0d582bd05b600143ac83731b4e025419b402b8f1a0344966878b0dee1bbc01580c5013a00cc2d2934f00dd00ce3c680d1259a00ac1f081d5013a54d43c5846d087210cc10f825f08ee0672015c6ef0dee1e3406892cd0a8614e4050878b001600cc0a895ff06b2056c0d5816d08ee097c1a2821f0c5611b4020802a82b757fc02c800506b2000419380952012369c90a913322e2141418483a716750256aff84a900b100cea5c836300660b7493c94c108724d3a019c363278e0254157815b000a01640198007065612a412440d1836602862c280d10141036eacf817881a303442c2959f05b503462c2959f2822031404e806e8143028423e80e301b5007e00f80d080c7007c0314013803e004a0c1c01f0305073e00f8224839b007c4ed41cb803e07620e4c01f039d071e00f81cc8037007c00d41c3803e2d1a08bc01f022d02be00f80ae8383007c1b441bb803e07020dbc01f1a9906d600f830e8363007c18341ad803e0b420d5c01f0525069e00f8282834b007c4dc419f803e1eca0cdc01f1385047e00f811e8197007c065418d803e26ca0c5c01f2dbd05ee00f8b1c82eb007c9cd416b803e25620b2c01f0395058600f936482bb007c0d54159803e05aa0abc01f185504be00f812e8223007c08840fb803e03ea0a6c01f1651050600f8bf4826b007c6274127803e3122091c01f188d02ee00f80ba8173007c05c4119803e2b2208ac01f187d039600f8c508143028406dd59f019d0366023818a80df01bc16d40bd80460b5a039c01f043100d60d8838a80470b4c02382fb0046182401a8065016a37d45a6800b034a545c553815f1642558c37c92d10d7605744e890b326760dac03988db18e500d60118047018200d405e8023008e545c48e8d48817b2d3414f8051803e0b3201ac047031657fc0b2402380460bec059801f0016014401182d3008e0bec12a800101c23534029824b0196047c01c8123006a02ac42c4051803e008c02882d3008e0bec29a80bd04aa0004070815f1a9a014c06c93c30d1a067c11d8311059a4cec03440d981c2092c58482ed02ae08240cd811a817b008c17d80b3803e047c08a82190db6213c0938039803e00e459482fd01b100e618082ff01bd008e005806500a20bec01185310c7a00e2052c48f240500e600f95ff05f60054065820d015e06244a7884f02ea3bb2011c0b5008e02940d695ff00a20b4c17d801f0a560164032811506d22a9c3cd8061007202340708022814b57fc02882fb0166181400a80a500b102ce00f82d3008e02cc5a3853708c20582059c0512bfe016417d8015014b0b24030805280a3007c16982fb00162a9c05280b3015e02f429895ff02b208340288258817b02cc00f80472bfe03040c580db022e0592059c2d3008e01949e181d11611029600f82d3154e0a4a029c01f0229012e029804b25da007c232805305f63d14302800b26ca0392029c15108ca118409a835d16c2169a018c00b0959007e018801f11023d12028c16f099a2afa018c14d0061008623f80a501420082024c5310e3900c60389279003e0b6a010c991049d007e353846b003e1a9c010804300a10086029801f0d4e00c4028801f0d4e001c0a6804928f614c40108597066a0384046831880a7007c08c86a6807314c43de83dd04721dbc2c6401fab0a00e43428d4900e2014c00f80bd0165007e00f80710d0a524c0a082d305f60e820a0d47b0b2e1a9ca96805328f609f41448e7d1d023a0c6c48b4f0efa0ee461c40b380e60502029c6851a9206340bd9493031a1a9ca96947b0092014c059418d8d0a352403880bd00e6007ea49801f0a6d011602b804505f60df20c5c09d0181054e8ad82812089044e0898eb501560cc2089c3151d7900861c3811280071f14385815300060084b80889b0d2632ca0c4c09d17fd05ee02380c082b70c6c0a6857a82ab57fc131414584aa59ba09dc5fb1af904a6300813a8227015c0894017802e0f0a092c12105e9047e005821a821b0e9c113410b841a0aaa066c223056902be005814480071f14001407382420dc2021c53500e60efc00080070a6208c4090807102a24d6c070943308ca02f416b80432a5e06b423587b30776045417089e480e706642988231024214ac1e4815b08ca1184a6080cd0792019400387e50f66086408a80af265a039c61186052dbe4e9c362807281cf398c13f89a4815f001c00881c70526240a051c10902420b04051810b036e06d40dd409389ee4cbc070406f8182011c16b4023843201bc1fe84090602058a005d585022a002c07380010a6a) (ReplayFast.packedGroup 6 0x18140af803c8037006c0384055934a398c1368fa68037019c01180550036027c03980e109ee039a02ac903023608bc039404f8c1a158a01dc021000e2c844e44037806e00ec0218068807700dc01d804f0092001c034404f80765264810800701aa1df400187cb004a0854213885f11724e340dd404987a201c416f8c5d021500ee01b877300e20834011820300020484118812529aa06bc37e852b09ea041c029403780e200948a79147006e008c2518f42806f009463d402f84f20442012c003005e00940d2402f80060eac03c8072804b0c0c0b7401f800201ca001c00b000606ec024801f016e1f4c01282292ab222d445888eb108e047c31d83bd0602184c2ee95df0e6206a409c80f30dae1b6c04187a100aa01cc032800f03e2037c1488163019a2f9c054830502fe4a82012c11f019601243e9801f016e18ec03d81a9027201f44b288b5116222dc44f88eb114a236401780f300ae015401b804f004a00bc079863b0fa61e9c39883b30a5601cc04182f70075015e36b866906160d1a01bc07b0092007c09c80cb00fa259445a88eb005e03cc45992d5016e06a4032803701be058c0d18073077e2044007801705360a741cf941b11ae015c2608443028901f62b9857500aa019406f4025804a14ac0414025883e58fc0128163072a0ecc02a807f00e501ee180804880f300841ca80b712ce0b145b4405782520582024c003026a05d409380fb00e2007c0298057009203942b9852b0336046403a94cb005607fc106897701dd012602480650299015e024814d00ca04d408a870b009205340298003024e03ec11680e500ae37b40908231072a05ac01090868093007c001812700e204d40ba805300f214ac03d816b00fa01240398811072a0454385857501f608b4145800f002e4dc414d86cf0676024c0458021020901f6144807b822a014c03c804900e603ec11695df051a03ecb1788b5108208b401583bf021a050203cc0fb03362ee408c404981f658bc45a880f045a0ecc36d84370b8204642958114803f000c00f81b5024d007e0da801e80773ccc0b1401f8006136403d4003800a01242978531003e148c02b800300fa314a001c6690102136403c804f0076020c09c86d700050206a60802108c236dc165820d2101015e07d80e5026a073c02986d700ad007e00f82350a6214bc0248005010203ec0728157024604640d2856b08e201d401583cf041a0054038815101b639e476e800f04d6076c1ad8e8c81030124002811f03820c0431d814f03f2013a02bc0fb034a0464072811500ea364a024c049003f001429785310a46047c06380570f9a0c0401c80af003e032c029816f2d19015e0638053034a04640a680e5156e0452024c11f00e21c8c02b80490b0e35c405587c2809314c402481e511b5015e2c381af046a18f402b81e880fb2b3402a84d3188501de0b4805c80df0d0c098406186ca03fc039405d81c201ca02dc98b06de01ca01ec6fd016100ee04282ff02b900de0dc932880630a64007402f8e1a0e9c02d402b8042044a014c8f5032d003e05e82da800b008401494110a5e014c2988005005657fc055800f08ba1194017814709b200dc11f8322805f051c0e6884f2982069c36d81b0805700a4a088531028e014c01782a70056074401e9411005214bc0298531028e0014017818307a22b5a015c523005500be02e802f00520074002852f0a62060c1e8894e805f001401494110a62051c3ee85bb111e081410480c5004608040488825037e49dc0d3400580525044298814700a614bc3ee803100b200ec03086cb291a0014062802305522b0c01785bb038a081410092c6805f161400e802e807700c401d805d80ba3d1400e888e80bb001c010941103a201dc087403b806200a4a088531028e014c153803b03a200f629184f48077063c02c40318876090a017c39300760d24b3d402b911e3d142dc802b01d21c642ef8af0805726f4365805909462cba014c071282200bc0158155005100ae3ee87910ec2144cacf8d0280531f7401787910ebe0aa40158513064e50447a281d1004613e40d08029006200ea014c531005100c6070836f272e0dec61682a0805f00ac28980d1005e00c201dc0592cf65c7c6e94031800e00842368523098600c2017d41102a900ae28987dd0b76082401787970f2a51a437b800713de00840bb8d0f005657fc91e82de805707142368db301ba24e413d802a805f1f742dd8209019e504406285132b3e00843cb8007005e3d14aff8ccf087a36e2017c0c5001e129a013c00b259500866ae802108ce11ac537828b11dd00866ae805d00de008c013846b164e118c02e94c100de008c0138097007602d401e818508ce11ac154805900fa10cc93c92e1004205c4a218081005e16242a185352ac60182040c03b007a0eba03ec285042d01be01e8375046606f202ec09700760174037803d002a01f40ca81eb03cd01be01e818508ce11ac199802f004614d40ca81990a6205941788153077206d4040405d807a126c0c2806f0666008c02e406f8932126c23581c524620d4401182812115017601e818508d600bc0cc8d9a805f00f41278087018201741584027804e001c1384027805e11ac78a8026805f040c01781fb210100be0c88028804f040c7cc9083106221ac46a850f08d64204017877f069a))) (q (ReplayFast.packedGroup 5 0x1143d48a65026611942548c9e802301c400c824d00e600440f7824d00e201cc00880190042030c16f80e12a6a350424d960a805b000c01c82fd05fe0fdc0ac401b805a001c13f8281003200840be4019803202ac10840198042093400c8073003600d411b800700d20d240a14035803201cc000802d80420be413f81ec8037093400b80190002006a00cc24d038e00d401e803b0ea6067c0108353064e02dc1aa824d0bfe00b4414886d2a5e0c940738019196239c46d44035807a00ec23094c1001a0d541a98327016e0dec01a403d80760934019803d038e54ba01ec24d00423504034803b01860d544ae877f06a60c9c05b85ff005a209c46a813b04fe0a04778403b8042093409b8d5e806b0e5401a81ab00b100d61269443015a06ac02f403386f60022014c00700b5005e003801680370084039801b01920d241268c02804f002c0cf401b867a01ba00bc00100b5004e310838506510006038806b0002004c0c981911abd004e000806b002a357c0008011808a0b7a000c01b00220004010807111ea0b041ab80f100060bf4005825502424bdc01980a305360a7400b8029025a044c013816104ce004c65680af0f2e0b1c2a38cde804f23d4013800880370044002803b00e20d5c000802102120474019800b053600d446d801b04e6044a01dc0050022047413080710066060400dc3390006047c065876d05fa0bfc05d4011800a004400d802107b5006e00881f30326002c65e83cc802300440c9800b07a1004e1469180802357fc01093d108da4f440f9807325ee0bec0108109016e1174036862f111e3d14008812103be43f446384bd05c2003c2bd401188ba051c0a595dd097a04aa002c071000a37cc00880e3154e509c34784c319e20a6c14e888f0b72300455c81f6802300340388005004211b4afa891b03ea2b92006c071000a14bc2328461031a53041e581b70c0a0b62002c01b00a602ac29785230a6200840028047007a1bf401d804b009e0044aa9800d00260154038829900a10156038829902f5004e098801302e5014664495110d3e045c2828088801b0084055801b08da14bc002803d1642148c027800d08b6130c02386fd009618f40c4404f800a006c2918047007a14bc37e80ab00760084025809b018218f40c48d3f0011012e01083611abd00f6291801b008e00f401080451abd00f6291801b007a011e01080ab08da008c02382bb03c6095c1f18b08807b02ac00d802100a614bc2918531009e016c1e880e109ee0c6402a80710b6e16e4b7a82e105c60ae200dc053015614bc29185310042001405b800708c2012ca60801b00a2008c02381010386) (q (ReplayFast.packedGroup 4 0x1184008810b18fe530400681aa8023004402940098016002400183b9023d00260008019002a0024064806b0046008402d803f000a0072004c06b0056000c08f80cb00120bfc146827300ea1f4448280bb00aa003a00ac01910a6000400c802d003e00d402f800f2a6a00541e78053001201a40a1838107060d3c02082b1008d00b602e801900660f3a00ed259262a014c05c80fb2c76044200cc021003a04f4298801d00060064011803905fa014c42d9259022200b4aa7401d8006006400f801d0a62019417e8053038258ec017401d8032080c00f8023032601847a2888f003a014200cc06b0032019429880030a560084029811f0096070417e8031025e0444493800305fa070408f8531007a00dc19784251bda0a8a00cc0190002014c01c805701ed006600c806b8bca00aa023c1c70059006629882df04ea14ac00080530022006402381d12aa5004602e808d0021006600c807280cf04dc0394013864e004a030c3270165017e0bf807280b70c9c0e54059851e01ca02bc327039101560c0807280a30c9c6cb401180222692027c327011d012e0088f14808f00447ce4045861a01ca01ec3bf00e500ee09f8072806b0d54039401b80ee023456b4019817e165a008c001049a004400c80608023004400c8021049a09fc140801b046e) (ReplayFast.packedGroup 3 0x1c4004846b000200240038005001a000c03b8009000a002c01380630062004a006c009000a005a001c009000e0004006800f00060024002800b0386008c02e814911b600940268cf5076e0ee40228aba801f00240028066801b0024002800b001a004401186050386003c00a800100161194003816701d60d04159804e802b0024002800108ca001c00d80528023001409e800901f200a2006c0050012002c00681c303160162006c009000a00a401d813d01e90016004846b000200240068043002200243a9800d0086001c0248c7f284e00140d5401180160832006c00d0012001c030400d801600242328007003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35331 : (runProg 6 (evenMask 217) (s35331,get4 s35331 0) p35331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s35331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,Z7151,(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R Z4761 u106 106),(R (R Z7801 u104 104) u118 118),(R u15 Z737 15)⟩,⟨Z1509,Z5638,Z1509,Z1509⟩,⟨(R u113 Z2569 113),Z6616,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3680,(R (R Z7276 u104 104) u118 118),(R u100 Z180 100)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z4914 u106 106),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R Z1922 u102 102),(R Z5848 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6762 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3879,(R Z7578 u94 94),(R u1 Z411 1)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5084,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2143,Z6091,Z2143,Z2143⟩,⟨(R Z3016 u106 106),(R Z6890 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z594,(R Z4488 u106 106),Z7686,Z594⟩,⟨Z1375,(R Z5370 u96 96),Z1375,Z1375⟩,⟨Z2367,Z6412,Z2367,Z2367⟩,⟨Z3196,(R Z7021 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z7177 u94 94),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z4798,(R Z7831 u104 104),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5706,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6663,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7340,(R u65 Z233 65)⟩,⟨Z1058,(R Z4972 u106 106),Z1058,Z1058⟩,⟨(R u38 Z1939 38),Z5867,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2880,(R Z6807 u94 94),Z2880,Z2880⟩⟩,⟨⟨Z471,Z4036,Z7599,Z471⟩,⟨Z1285,Z5137,Z1285,Z1285⟩,⟨Z2241,(R Z6143 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z6915 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4552 u96 96),(R Z7711 u94 94),(R u15 Z622 15)⟩,⟨Z1400,Z5413,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6472,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7051 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z7226,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4847,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1736 u36 36),(R Z5741 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2679 100),Z6714,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3767,(R Z7375 u118 118),(R Z295 u102 102)⟩,⟨(R u24 Z1088 24),(R (R Z5005 u96 96) u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2024 u104 104),(R Z5988 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z502,Z4120,(R Z7632 u118 118),Z502⟩,⟨Z1301,Z5179,Z1301,Z1301⟩,⟨Z2319,Z6204,Z2319,Z2319⟩,⟨Z3108,Z6970,Z3108,Z3108⟩⟩,⟨⟨Z683,(R Z4672 u106 106),(R Z7739 u118 118),Z683⟩,⟨Z1424,(R Z5538 u96 96),Z1424,Z1424⟩,⟨(R u49 Z2514 49),(R (R Z6527 u94 94) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7099,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z7249,(R u65 Z117 65)⟩,⟨Z917,(R Z4883 u106 106),Z917,Z917⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5826,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2745 113),(R Z6737 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R (R Z7442 u94 94) u118 118),(R u79 Z344 79)⟩,⟨(R u87 Z1167 87),Z5042,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2095,Z6032,Z2095,Z2095⟩,⟨Z2987,(R Z6861 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z551 79),Z4311,(R Z7660 u104 104),(R u79 Z551 79)⟩,⟨Z1330,(R Z5341 u96 96),Z1330,Z1330⟩,⟨Z2351,Z6260,Z2351,Z2351⟩,⟨(R u127 Z3152 127),Z6993,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z712,Z4724,Z7758,Z712⟩,⟨Z1473,Z5578,Z1473,Z1473⟩,⟨(R u113 Z2535 113),(R Z6563 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),(R Z7124 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,(R (R Z7156 u104 104) u118 118),(R u1 Z14 1)⟩,⟨(R u79 Z744 79),Z4766,(R Z7813 u118 118),(R u79 Z744 79)⟩,⟨Z1513,Z5652,Z1513,Z1513⟩,⟨(R u113 Z2576 113),(R Z6624 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z194,Z3689,Z7287,Z194⟩,⟨(R u24 (R u20 Z987 20) 24),Z4919,(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u38 Z1927 38),Z5853,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6768 u94 94),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R (R Z7586 u94 94) u118 118),(R u65 Z434 65)⟩,⟨Z1259,Z5103,Z1259,Z1259⟩,⟨Z2153,Z6100,Z2153,Z2153⟩,⟨(R u63 Z3023 63),Z6897,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z602,Z4512,(R (R Z7690 u94 94) u104 104),Z602⟩,⟨Z1387,Z5394,Z1387,Z1387⟩,⟨Z2384,Z6428,Z2384,Z2384⟩,⟨Z3201,(R Z7032 u118 118),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7185,Z35⟩,⟨(R u15 Z765 15),(R Z4819 u106 106),Z7839,(R u15 Z765 15)⟩,⟨Z1659,(R Z5728 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6672,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3737,(R Z7350 u94 94),Z247⟩,⟨Z1076,Z4979,Z1076,Z1076⟩,⟨(R u38 Z1943 38),Z5890,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6812,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z480,Z4048,(R Z7610 u118 118),Z480⟩,⟨Z1289,(R Z5145 u96 96),Z1289,Z1289⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6159,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3086,(R Z6930 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z645 79),Z4632,(R (R (R Z7716 u94 94) u104 104) u118 118),(R u79 Z645 79)⟩,⟨Z1404,Z5417,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6492,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7061 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R Z7231 u104 104),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4853 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5747 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2690 100),(R Z6720 u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z299 u102 102),Z3793,Z7387,(R Z299 u102 102)⟩,⟨(R u24 Z1092 24),(R Z5009 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2032 38),Z6000,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2956 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4160,(R Z7637 u94 94),(R Z509 u106 106)⟩,⟨Z1305,Z5183,Z1305,Z1305⟩,⟨Z2329,Z6220,Z2329,Z2329⟩,⟨Z3112,(R Z6975 u104 104),Z3112,Z3112⟩⟩,⟨⟨Z691,Z4680,Z7744,Z691⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5559 u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2518 49),Z6536,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7106,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,Z7254,(R u65 Z128 65)⟩,⟨(R Z967 u84 84),Z4889,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1860 100),Z5833,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u38 Z2767 38),Z6745,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z366,Z3858,Z7447,Z366⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5046,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2108,Z6052,Z2108,Z2108⟩,⟨Z2991,(R Z6866 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z562,Z4420,Z7666,Z562⟩,⟨(R Z1337 u94 94),Z5350,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2355,Z6280,Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z6998,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4735,(R Z7766 u118 118),(R Z721 u94 94)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5584,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2540 113),Z6572,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z7129,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z7162,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),Z4787,(R Z7819 u104 104),(R u79 Z750 79)⟩,⟨Z1518,(R Z5659 u96 96),Z1518,Z1518⟩,⟨(R u49 Z2595 49),(R Z6639 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3697,(R Z7292 u118 118),(R u1 Z207 1)⟩,⟨Z1023,(R Z4941 u96 96),Z1023,Z1023⟩,⟨(R u38 Z1931 38),Z5857,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2859,Z6773,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R Z7590 u104 104),(R u65 Z446 65)⟩,⟨Z1265,Z5113,Z1265,Z1265⟩,⟨Z2189,Z6123,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6902,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4528 u96 96) u106 106),(R (R Z7695 u94 94) u118 118),(R u108 Z606 108)⟩,⟨(R Z1392 u95 95),(R Z5402 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2397 u106 106),Z6448,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7040,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z7195 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R Z4827 u96 96),(R Z7849 u118 118),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5732 u96 96) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R Z6696 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z275,Z3758,(R Z7355 u104 104),Z275⟩,⟨(R u24 Z1080 24),Z4988,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1978,Z5959,Z1978,Z1978⟩,⟨(R u49 Z2914 49),Z6817,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z484,(R Z4080 u96 96),(R Z7615 u104 104),Z484⟩,⟨Z1293,Z5168,Z1293,Z1293⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6172,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3096 u44 44),Z6943,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4648,(R Z7729 u94 94),(R u79 Z656 79)⟩,⟨(R u20 Z1408 20),Z5519,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2477 u44 44),(R Z6500 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),Z7072,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z87,Z3598,Z7237,Z87⟩,⟨Z889,(R Z4857 u96 96),Z889,Z889⟩,⟨(R u100 Z1796 100),(R Z5751 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2705 49),Z6727,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3816,(R Z7397 u118 118),(R u15 Z318 15)⟩,⟨Z1096,Z5032,Z1096,Z1096⟩,⟨Z2039,Z6016,Z2039,Z2039⟩,⟨Z2966,Z6842,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z518 15),Z4180,(R Z7642 u94 94),(R u15 Z518 15)⟩,⟨Z1316,Z5189,Z1316,Z1316⟩,⟨Z2342,Z6231,Z2342,Z2342⟩,⟨(R u108 Z3116 108),(R Z6982 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z695,Z4696,(R Z7748 u104 104),Z695⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5566 u106 106),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2527 113),(R Z6543 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z7112,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z141,Z3642,(R Z7263 u118 118),Z141⟩,⟨(R u24 (R u20 Z975 20) 24),Z4898,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R u38 Z1873 38),(R Z5839 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2775,Z6751,Z2775,Z2775⟩⟩,⟨⟨Z380,Z3864,(R Z7466 u118 118),Z380⟩,⟨(R (R u87 Z1181 87) u95 95),Z5052,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2125,Z6064,Z2125,Z2125⟩,⟨Z3002,Z6871,Z3002,Z3002⟩⟩,⟨⟨Z576,Z4448,(R (R Z7671 u104 104) u118 118),Z576⟩,⟨Z1341,Z5360,Z1341,Z1341⟩,⟨(R u38 Z2359 38),Z6316,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3175,Z7010,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),(R Z4744 u106 106),Z7770,(R u15 Z727 15)⟩,⟨(R Z1499 u95 95),(R (R Z5601 u96 96) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2544 49),Z6588,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7134,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7170 u118 118),(R u65 Z25 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4793,(R Z7827 u104 104),(R (R u79 Z757 79) u95 95)⟩,⟨Z1525,(R Z5689 u106 106),Z1525,Z1525⟩,⟨(R u49 Z2606 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3706,(R Z7330 u118 118),(R u65 Z225 65)⟩,⟨(R u87 Z1051 87),Z4950,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u38 Z1935 38),Z5862,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2871,Z6778,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),Z4020,(R Z7595 u118 118),(R u65 Z452 65)⟩,⟨Z1274,(R Z5127 u96 96),Z1274,Z1274⟩,⟨(R u108 Z2218 108),Z6132,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3056 127),Z6909,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4540 u96 96),(R Z7706 u94 94),(R u108 Z611 108)⟩,⟨(R u20 Z1396 20),Z5408,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2401,Z6460,Z2401,Z2401⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7046 u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,(R Z7216 u94 94),(R u1 Z44 1)⟩,⟨(R u79 Z791 79),(R Z4838 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5737 u96 96) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2656 20),Z6707,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z285,Z3762,Z7361,Z285⟩,⟨Z1084,Z4997,Z1084,Z1084⟩,⟨Z2001,Z5968,Z2001,Z2001⟩,⟨(R u49 Z2932 49),Z6825,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z491,Z4100,(R Z7628 u118 118),Z491⟩,⟨Z1297,(R Z5175 u106 106),Z1297,Z1297⟩,⟨Z2295,Z6195,Z2295,Z2295⟩,⟨Z3101,Z6962,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),(R Z4658 u106 106),Z7733,(R u79 Z660 79)⟩,⟨(R u20 Z1412 20),Z5530,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u108 Z2493 108),(R Z6512 u94 94),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3255 127),(R Z7080 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R Z7244 u94 94),(R u1 Z92 1)⟩,⟨(R Z912 u84 84),Z4878,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1808,(R Z5819 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z6731,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3829,(R Z7432 u118 118),(R u79 Z335 79)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5038 u106 106),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u38 Z2046 38),Z6025,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2978,Z6847,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z543 79),(R Z4288 u106 106),Z7648,(R u79 Z543 79)⟩,⟨Z1323,(R Z5333 u106 106),Z1323,Z1323⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨(R u63 Z3127 63),(R Z6988 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,Z4710,(R Z7753 u104 104),Z704⟩,⟨Z1454,(R Z5571 u106 106),Z1454,Z1454⟩,⟨(R u113 Z2531 113),Z6555,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7117,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z172,Z3649,(R Z7270 u118 118),Z172⟩,⟨(R u20 Z979 20),Z4902,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1912,(R Z5843 u106 106),Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z6756,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3874,(R Z7486 u118 118),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1197 24),Z5074,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2134 u106 106),(R Z6076 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),Z6880,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z589 u44 44),Z4464,Z7682,(R Z589 u44 44)⟩,⟨Z1366,(R (R Z5366 u96 96) u106 106),Z1366,Z1366⟩,⟨(R u38 Z2363 38),(R Z6405 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3188,(R Z7016 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z732 15),Z4752,(R Z7794 u118 118),(R u15 Z732 15)⟩,⟨Z1504,(R Z5607 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R Z6603 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z7146,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7152 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z4762,(R Z7802 u104 104),(R u15 Z741 15)⟩,⟨Z1510,Z5639,Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6619,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3684,(R Z7277 u104 104),(R u100 Z182 100)⟩,⟨(R u20 Z984 20),Z4915,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1923,(R Z5849 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6763,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R Z7579 u94 94),(R u1 Z414 1)⟩,⟨(R u24 Z1202 24),Z5085,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2144,Z6092,Z2144,Z2144⟩,⟨(R Z3017 u106 106),Z6891,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u108 Z595 108),Z4500,(R Z7687 u118 118),(R u108 Z595 108)⟩,⟨Z1376,(R Z5371 u96 96),Z1376,Z1376⟩,⟨(R u38 Z2368 38),Z6416,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3197,Z7024,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7178,(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4813,(R (R Z7832 u104 104) u118 118),(R u15 Z762 15)⟩,⟨(R u24 Z1617 24),Z5707,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2623 113),Z6664,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3724,(R Z7341 u118 118),(R u65 Z237 65)⟩,⟨(R u87 Z1063 87),Z4975,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u38 Z1940 38),Z5869,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6808,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z472,Z4038,Z7601,Z472⟩,⟨Z1286,(R Z5140 u96 96),Z1286,Z1286⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6144 u104 104),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3071,Z6922,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z630 15),(R Z4621 u106 106),(R (R Z7712 u94 94) u104 104),(R u15 Z630 15)⟩,⟨Z1401,Z5414,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6480,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),Z7052,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R Z7227 u94 94),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4848,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1754 100),(R Z5742 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2681 100),Z6715,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z296 u102 102),Z3771,(R Z7380 u104 104),(R Z296 u102 102)⟩,⟨(R u24 Z1089 24),(R Z5006 u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2027 u104 104),Z5991,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6833 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z506,Z4140,(R Z7633 u94 94),Z506⟩,⟨Z1302,Z5180,Z1302,Z1302⟩,⟨Z2326,(R Z6207 u104 104),Z2326,Z2326⟩,⟨(R u108 Z3109 108),(R Z6971 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z688,Z4674,Z7740,Z688⟩,⟨Z1430,(R Z5539 u96 96),Z1430,Z1430⟩,⟨(R u49 Z2515 49),(R (R Z6528 u94 94) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z7100 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7250 u104 104),(R u65 Z118 65)⟩,⟨(R u87 Z960 87),(R Z4885 u106 106),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5827,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2750 u118 118),Z6738,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3848,Z7444,(R u87 (R u79 Z346 79) 87)⟩,⟨(R u87 Z1168 87),Z5043,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2104,Z6035,Z2104,Z2104⟩,⟨Z2988,Z6862,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z555 79),(R Z4380 u96 96),Z7663,(R u79 Z555 79)⟩,⟨Z1334,(R Z5345 u106 106),Z1334,Z1334⟩,⟨Z2352,Z6264,Z2352,Z2352⟩,⟨(R u127 Z3153 127),(R Z6994 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z715,Z4728,Z7763,Z715⟩,⟨Z1490,Z5581,Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R Z6564 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R Z7125 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R Z7157 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z746 79),Z4767,Z7814,(R u79 Z746 79)⟩,⟨Z1514,(R Z5655 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2577 113),Z6628,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3690,(R Z7288 u118 118),(R u1 Z200 1)⟩,⟨(R u24 (R u20 Z988 20) 24),Z4920,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R u38 Z1928 38),Z5854,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2849 127),Z6769,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R Z7587 u94 94),(R u65 Z437 65)⟩,⟨Z1260,(R Z5104 u96 96),Z1260,Z1260⟩,⟨Z2154,Z6104,Z2154,Z2154⟩,⟨(R u63 Z3024 63),Z6898,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z603,(R Z4524 u96 96),(R Z7691 u94 94),Z603⟩,⟨(R Z1388 u95 95),(R Z5399 u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2390,(R Z6441 u118 118),Z2390,Z2390⟩,⟨Z3209,(R Z7034 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R Z7186 u118 118),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z4822,(R Z7840 u118 118),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5729 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6691,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3738,(R (R Z7351 u94 94) u118 118),(R u38 Z262 38)⟩,⟨(R u24 Z1077 24),(R Z4980 u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z1944 38),Z5918,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6814,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z481,Z4052,Z7611,Z481⟩,⟨Z1290,(R Z5146 u96 96),Z1290,Z1290⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6163 u118 118),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6935 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4636,(R (R Z7717 u94 94) u104 104),(R u79 Z646 79)⟩,⟨(R u20 Z1405 20),(R Z5510 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2454,(R Z6493 u94 94),Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z7062,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,Z7232,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4854 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5748 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2695 u84 84),Z6721,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z300,Z3810,Z7392,Z300⟩,⟨Z1093,(R Z5010 u96 96),Z1093,Z1093⟩,⟨(R u38 Z2033 38),(R Z6003 u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2958 113),(R Z6838 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4164 u106 106),(R Z7639 u94 94),(R Z510 u106 106)⟩,⟨Z1306,Z5186,Z1306,Z1306⟩,⟨Z2330,Z6223,Z2330,Z2330⟩,⟨(R u108 Z3113 108),Z6978,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z692,Z4684,Z7745,Z692⟩,⟨(R Z1443 u96 96),Z5562,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2524 49),Z6537,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R Z7107 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z7255 u118 118),(R u65 Z129 65)⟩,⟨(R u24 (R u20 Z971 20) 24),Z4890,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5834,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2768,(R Z6746 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u24 Z369 24),Z3860,Z7449,(R u24 Z369 24)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5047,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2109,Z6056,Z2109,Z2109⟩,⟨Z2992,(R (R Z6867 u104 104) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z565,(R Z4428 u96 96),(R Z7667 u104 104),Z565⟩,⟨Z1338,Z5351,Z1338,Z1338⟩,⟨(R u38 Z2356 38),(R Z6288 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3164 127),(R Z6999 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4737,Z7767,(R Z722 u94 94)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5585,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2541,(R Z6575 u104 104),Z2541,Z2541⟩,⟨Z3319,(R Z7130 u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7167,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R Z4788 u96 96),(R Z7820 u104 104),(R u79 Z751 79)⟩,⟨Z1519,(R Z5660 u96 96),Z1519,Z1519⟩,⟨(R u49 Z2596 49),(R Z6640 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3699,Z7297,(R u1 Z211 1)⟩,⟨(R Z1045 u23 23),(R Z4945 u106 106),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R u38 Z1932 38),Z5858,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2860,Z6775,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z447 65),Z3993,Z7591,(R u65 Z447 65)⟩,⟨Z1267,Z5114,Z1267,Z1267⟩,⟨(R Z2212 u44 44),Z6124,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z6905,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4530 u96 96),(R Z7696 u94 94),(R u108 Z607 108)⟩,⟨(R Z1393 u95 95),Z5404,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2398 u102 102),(R Z6451 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3226 u94 94),Z7041,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,Z7199,(R u1 Z41 1)⟩,⟨(R u79 Z786 79),Z4832,Z7850,(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5734 u96 96) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6700,Z2647,Z2647⟩⟩,⟨⟨Z276,Z3759,Z7356,Z276⟩,⟨Z1081,Z4989,Z1081,Z1081⟩,⟨Z1983,Z5960,Z1983,Z1983⟩,⟨(R u49 Z2917 49),(R Z6818 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z485,Z4092,(R (R Z7616 u104 104) u118 118),Z485⟩,⟨Z1294,Z5169,Z1294,Z1294⟩,⟨(R u108 Z2287 108),Z6184,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3097 u44 44),(R Z6944 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4650 u106 106),(R (R Z7730 u94 94) u118 118),(R u79 Z657 79)⟩,⟨(R u20 Z1409 20),(R Z5521 u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2478,(R Z6504 u94 94),Z2478,Z2478⟩,⟨(R u127 Z3251 127),Z7074,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3602,(R Z7238 u94 94),Z88⟩,⟨Z907,(R Z4858 u96 96),Z907,Z907⟩,⟨(R u100 Z1797 100),(R Z5752 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2706 49),Z6728,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3820,Z7413,(R u79 Z328 79)⟩,⟨Z1108,Z5033,Z1108,Z1108⟩,⟨Z2040,Z6019,Z2040,Z2040⟩,⟨Z2968,Z6844,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z519 15),Z4184,Z7644,(R u15 Z519 15)⟩,⟨Z1317,Z5191,Z1317,Z1317⟩,⟨Z2343,Z6232,Z2343,Z2343⟩,⟨(R u108 Z3117 108),(R Z6984 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z696,Z4700,(R Z7750 u104 104),Z696⟩,⟨Z1447,(R Z5567 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6544 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z7114,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3644,(R Z7265 u104 104),(R u20 Z149 20)⟩,⟨(R u24 (R u20 Z976 20) 24),Z4899,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z1887,(R Z5840 u106 106),Z1887,Z1887⟩,⟨Z2806,Z6752,Z2806,Z2806⟩⟩,⟨⟨Z390,Z3866,(R Z7470 u104 104),Z390⟩,⟨(R u24 (R u20 Z1193 20) 24),Z5053,(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨(R Z2130 u106 106),Z6068,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3004,Z6873,Z3004,Z3004⟩⟩,⟨⟨Z577,Z4452,(R Z7672 u104 104),Z577⟩,⟨Z1355,Z5361,Z1355,Z1355⟩,⟨Z2360,Z6336,Z2360,Z2360⟩,⟨Z3177,Z7012,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),Z4747,(R Z7779 u104 104),(R u15 Z728 15)⟩,⟨Z1501,(R Z5604 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2545 49),(R Z6595 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,(R Z7135 u118 118),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7171,(R u65 Z27 65)⟩,⟨Z758,Z4795,(R (R Z7828 u104 104) u118 118),Z758⟩,⟨Z1526,Z5693,Z1526,Z1526⟩,⟨(R u49 Z2608 49),(R Z6651 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7332 u94 94),(R u65 Z226 65)⟩,⟨(R u87 Z1052 87),Z4951,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u38 Z1936 38),Z5863,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u24 Z2872 24),Z6783,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z455,(R Z4024 u106 106),Z7596,Z455⟩,⟨Z1277,Z5134,Z1277,Z1277⟩,⟨(R u108 Z2219 108),Z6136,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3057 127),(R Z6910 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z612,(R Z4542 u96 96),(R Z7708 u94 94),Z612⟩,⟨Z1397,Z5409,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6464,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z7047,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R Z7220 u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z793 79),(R Z4842 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1712,(R Z5738 u96 96),Z1712,Z1712⟩,⟨(R u20 Z2665 20),Z6708,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z287,Z3763,(R Z7363 u104 104),Z287⟩,⟨Z1085,Z5000,Z1085,Z1085⟩,⟨Z2015,Z5980,Z2015,Z2015⟩,⟨(R u113 Z2940 113),Z6826,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z496,Z4104,Z7629,Z496⟩,⟨Z1298,(R Z5176 u106 106),Z1298,Z1298⟩,⟨Z2300,Z6196,Z2300,Z2300⟩,⟨(R u108 Z3105 108),(R Z6964 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z669,(R Z4660 u106 106),(R Z7734 u104 104),Z669⟩,⟨Z1413,Z5531,Z1413,Z1413⟩,⟨(R Z2504 u104 104),(R Z6520 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),Z7095,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7245 u94 94),(R u1 Z104 1)⟩,⟨(R Z913 u84 84),Z4879,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1817,(R Z5820 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6732,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3830,(R Z7434 u94 94),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5039 u106 106),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R Z2055 u36 36),Z6027,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2981,(R Z6856 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z544 79),Z4304,Z7649,(R u79 Z544 79)⟩,⟨Z1324,Z5337,Z1324,Z1324⟩,⟨Z2348,(R Z6252 u94 94),Z2348,Z2348⟩,⟨(R u63 Z3128 63),(R Z6989 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z706,Z4712,Z7755,Z706⟩,⟨Z1465,Z5572,Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6559,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7118 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3651,(R Z7272 u104 104),(R u100 Z174 100)⟩,⟨(R u20 Z980 20),Z4905,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1918 u102 102),(R Z5845 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2823 63),(R Z6757 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3875,(R Z7567 u94 94),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1198 24),Z5075,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2135,Z6080,Z2135,Z2135⟩,⟨Z3013,(R Z6881 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R Z590 u44 44),Z4468,(R Z7683 u118 118),(R Z590 u44 44)⟩,⟨Z1369,(R Z5367 u96 96),Z1369,Z1369⟩,⟨Z2364,(R Z6407 u94 94),Z2364,Z2364⟩,⟨Z3190,(R Z7018 u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z733 15),Z4754,(R Z7797 u104 104),(R u15 Z733 15)⟩,⟨Z1506,(R Z5625 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2549 49),(R Z6604 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z7148,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R Z7154 u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),Z4764,Z7804,(R u79 Z742 79)⟩,⟨Z1511,Z5640,Z1511,Z1511⟩,⟨(R u113 Z2571 113),Z6620,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3686,Z7279,(R u100 Z185 100)⟩,⟨(R u20 Z985 20),Z4917,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u38 Z1925 38),(R Z5851 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6764,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R (R Z7581 u94 94) u104 104),(R u1 Z415 1)⟩,⟨Z1235,Z5086,Z1235,Z1235⟩,⟨Z2145,(R Z6095 u118 118),Z2145,Z2145⟩,⟨Z3018,(R Z6894 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z600 108),Z4504,(R Z7688 u94 94),(R u108 Z600 108)⟩,⟨Z1381,(R Z5372 u96 96),Z1381,Z1381⟩,⟨Z2377,(R Z6423 u104 104),Z2377,Z2377⟩,⟨Z3198,Z7026,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7181 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z4815 u96 96),Z7837,(R u15 Z763 15)⟩,⟨(R u24 Z1620 24),(R (R Z5725 u96 96) u106 106),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2624 113),(R Z6667 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3733,Z7342,(R u65 Z238 65)⟩,⟨(R u87 Z1064 87),Z4976,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u38 Z1941 38),Z5870,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6810,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z475,Z4040,(R Z7603 u118 118),Z475⟩,⟨Z1287,(R (R Z5141 u96 96) u106 106),Z1287,Z1287⟩,⟨(R u108 Z2274 108),Z6155,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3073,(R Z6925 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z633 15),(R Z4624 u106 106),(R (R Z7714 u94 94) u104 104),(R u15 Z633 15)⟩,⟨(R u20 Z1402 20),Z5415,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6487 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z7056,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,Z7228,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4851 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5743 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u100 Z2685 100),Z6718,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z297 u102 102),Z3773,(R (R Z7381 u104 104) u118 118),(R Z297 u102 102)⟩,⟨(R u24 Z1090 24),(R Z5007 u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2028 u104 104),Z5992,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6835 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4144,(R Z7635 u94 94),(R Z507 u106 106)⟩,⟨Z1303,Z5181,Z1303,Z1303⟩,⟨Z2327,(R Z6208 u104 104),Z2327,Z2327⟩,⟨Z3110,Z6972,Z3110,Z3110⟩⟩,⟨⟨Z689,Z4676,(R Z7741 u104 104),Z689⟩,⟨Z1436,(R Z5540 u96 96),Z1436,Z1436⟩,⟨(R u49 Z2516 49),(R Z6532 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3265 63),Z7104,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7251,(R u65 Z126 65)⟩,⟨(R u87 Z961 87),(R Z4886 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5828,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u38 Z2756 38),(R Z6741 u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z353,Z3849,Z7445,Z353⟩,⟨(R u87 Z1171 87),Z5044,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2105,Z6036,Z2105,Z2105⟩,⟨Z2989,(R Z6863 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z556 79),(R Z4396 u106 106),Z7664,(R u79 Z556 79)⟩,⟨(R Z1335 u94 94),Z5348,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2353 38),(R Z6268 u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3154 127),Z6995,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4732,(R Z7764 u118 118),(R Z718 u94 94)⟩,⟨Z1491,Z5582,Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6567,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u96 96),(R (R Z7126 u94 94) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z7159,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4785,(R Z7815 u118 118),(R u79 Z747 79)⟩,⟨Z1515,(R (R Z5656 u96 96) u106 106),Z1515,Z1515⟩,⟨(R Z2593 u118 118),(R Z6631 u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3691,(R Z7290 u118 118),(R u1 Z201 1)⟩,⟨(R u24 (R u20 Z989 20) 24),Z4938,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R u38 Z1929 38),Z5855,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6771,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7588,(R u65 Z440 65)⟩,⟨Z1262,Z5111,Z1262,Z1262⟩,⟨Z2155,Z6108,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z6899 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4525 u96 96) u106 106),(R Z7693 u94 94),(R u108 Z604 108)⟩,⟨(R Z1389 u95 95),(R Z5400 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6443 u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3215,Z7035,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z7187,(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4823,Z7841,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5730 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6692,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3739,(R Z7352 u94 94),(R u38 Z263 38)⟩,⟨(R u24 Z1078 24),(R Z4984 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u38 Z1946 38),Z5955,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6815,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z482,Z4072,(R Z7612 u104 104),Z482⟩,⟨Z1291,(R Z5147 u96 96),Z1291,Z1291⟩,⟨(R u108 Z2278 108),(R Z6164 u118 118),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3094 u44 44),Z6936,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4640,(R Z7722 u94 94),(R u79 Z647 79)⟩,⟨Z1406,(R Z5514 u106 106),Z1406,Z1406⟩,⟨(R Z2475 u44 44),(R Z6495 u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3248 127),(R Z7066 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7235,(R u65 Z70 65)⟩,⟨Z864,(R Z4855 u96 96),Z864,Z864⟩,⟨(R Z1788 u36 36),(R Z5749 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6723,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3813,(R Z7395 u118 118),(R u15 Z309 15)⟩,⟨Z1094,(R Z5011 u96 96),Z1094,Z1094⟩,⟨(R u38 Z2034 38),(R Z6004 u104 104),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2961,Z6840,Z2961,Z2961⟩⟩,⟨⟨(R Z511 u106 106),Z4168,(R Z7640 u94 94),(R Z511 u106 106)⟩,⟨Z1307,Z5187,Z1307,Z1307⟩,⟨Z2338,(R Z6227 u118 118),Z2338,Z2338⟩,⟨(R u108 Z3114 108),Z6979,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z693,Z4688,(R Z7746 u118 118),Z693⟩,⟨(R Z1444 u84 84),Z5563,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2525 113),Z6539,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7108,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7256,(R u65 Z130 65)⟩,⟨(R u20 Z973 20),Z4891,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5835,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u38 Z2769 38),Z6747,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3861,Z7450,(R u24 Z372 24)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5050,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2121,(R Z6060 u94 94),Z2121,Z2121⟩,⟨Z2995,(R Z6868 u104 104),Z2995,Z2995⟩⟩,⟨⟨Z567,Z4440,(R Z7669 u104 104),Z567⟩,⟨(R Z1339 u94 94),(R Z5352 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u38 Z2357 38),Z6292,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3165 127),Z7000,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4740 u96 96),(R Z7768 u118 118),(R Z723 u94 94)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5586,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2542 49),(R Z6576 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z7131,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z7168 u118 118),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4791,(R (R Z7821 u104 104) u118 118),(R u79 Z753 79)⟩,⟨Z1520,(R Z5661 u96 96),Z1520,Z1520⟩,⟨(R u49 Z2597 49),(R Z6643 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3703,(R Z7305 u118 118),(R u1 Z213 1)⟩,⟨(R Z1046 u23 23),Z4948,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u38 Z1933 38),Z5859,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2862,Z6776,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z449 65),(R Z4006 u96 96),Z7593,(R u65 Z449 65)⟩,⟨Z1268,(R Z5116 u96 96),Z1268,Z1268⟩,⟨(R Z2214 u44 44),(R Z6128 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6906 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4532 u96 96),(R Z7697 u94 94),(R u108 Z609 108)⟩,⟨Z1394,Z5405,Z1394,Z1394⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6452 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7042 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R Z7200 u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z4835,(R Z7851 u118 118),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5735 u96 96) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R Z6703 u118 118),Z2652,Z2652⟩⟩,⟨⟨Z281,Z3760,Z7359,Z281⟩,⟨Z1082,Z4990,Z1082,Z1082⟩,⟨Z1984,Z5963,Z1984,Z1984⟩,⟨(R u49 Z2920 49),Z6819,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z486,(R Z4096 u106 106),(R Z7617 u104 104),Z486⟩,⟨Z1295,(R Z5173 u106 106),Z1295,Z1295⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6188,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3099,(R Z6960 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z658 79),(R Z4652 u106 106),(R Z7731 u94 94),(R u79 Z658 79)⟩,⟨Z1410,Z5528,Z1410,Z1410⟩,⟨(R Z2479 u44 44),(R (R Z6507 u94 94) u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7075 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3604,(R Z7240 u94 94),(R u1 Z89 1)⟩,⟨Z908,(R Z4876 u106 106),Z908,Z908⟩,⟨(R u100 Z1798 100),(R Z5817 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2707 49),(R Z6729 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,(R Z7421 u118 118),(R u79 Z331 79)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5034,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u38 Z2044 38),(R Z6023 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2976,Z6845,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z531 15),Z4188,(R Z7645 u104 104),(R u15 Z531 15)⟩,⟨Z1318,Z5192,Z1318,Z1318⟩,⟨Z2344,Z6236,Z2344,Z2344⟩,⟨Z3119,(R (R Z6985 u94 94) u104 104),Z3119,Z3119⟩⟩,⟨⟨Z697,Z4704,(R Z7751 u104 104),Z697⟩,⟨Z1452,(R Z5568 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z7115,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3645,Z7268,(R u20 Z158 20)⟩,⟨(R u24 (R u20 Z977 20) 24),Z4900,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z1891,(R Z5841 u106 106),Z1891,Z1891⟩,⟨(R u63 Z2808 63),(R Z6753 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3868,(R (R Z7472 u104 104) u118 118),(R Z400 u88 88)⟩,⟨(R u24 (R u20 Z1194 20) 24),Z5054,(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨(R Z2131 u106 106),Z6071,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3006,Z6878,Z3006,Z3006⟩⟩,⟨⟨Z579,Z4456,Z7675,Z579⟩,⟨Z1362,Z5362,Z1362,Z1362⟩,⟨Z2361,Z6348,Z2361,Z2361⟩,⟨Z3182,(R Z7014 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z730 15),Z4748,(R (R Z7780 u104 104) u118 118),(R u15 Z730 15)⟩,⟨Z1502,(R Z5605 u96 96),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R Z6596 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z7136,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7172 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4796,(R Z7829 u104 104),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5694,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6652 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,Z7333,(R u65 Z227 65)⟩,⟨(R u87 Z1053 87),Z4966,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u38 Z1937 38),Z5864,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u24 Z2875 24),(R Z6791 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z459,Z4032,Z7597,Z459⟩,⟨Z1282,Z5135,Z1282,Z1282⟩,⟨(R u108 Z2223 108),Z6139,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3061 127),Z6913,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R Z4544 u96 96),(R Z7709 u94 94),Z618⟩,⟨Z1398,Z5411,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6467 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z7049,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,Z7224,(R u65 Z62 65)⟩,⟨(R Z810 u96 96),Z4845,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u38 Z1729 38),(R Z5739 u96 96),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2668 u36 36),(R Z6711 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z290,Z3764,(R Z7370 u104 104),Z290⟩,⟨Z1086,Z5001,Z1086,Z1086⟩,⟨Z2016,Z5984,Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R Z6827 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z497,Z4112,(R Z7630 u118 118),Z497⟩,⟨Z1299,(R Z5177 u106 106),Z1299,Z1299⟩,⟨Z2317,Z6199,Z2317,Z2317⟩,⟨Z3106,Z6968,Z3106,Z3106⟩⟩,⟨⟨Z671,(R Z4664 u106 106),Z7735,Z671⟩,⟨(R u20 Z1414 20),(R (R Z5535 u96 96) u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2509 49),(R Z6523 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R Z7096 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7246 u94 94) u118 118),(R u65 Z115 65)⟩,⟨(R Z914 u84 84),Z4880,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5823,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2743 113),Z6735,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3831,(R (R Z7437 u94 94) u104 104),(R u79 Z341 79)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5040 u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨Z2984,Z6859,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z545 79),Z4306,(R Z7650 u118 118),(R u79 Z545 79)⟩,⟨Z1328,Z5338,Z1328,Z1328⟩,⟨Z2349,Z6255,Z2349,Z2349⟩,⟨(R u63 Z3140 63),(R (R Z6990 u94 94) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z708,Z4716,Z7756,Z708⟩,⟨Z1470,Z5573,Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z6560,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),(R Z7120 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3671,(R Z7274 u104 104),(R u100 Z176 100)⟩,⟨(R u24 (R u20 Z981 20) 24),Z4909,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z1919 u102 102),(R Z5846 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2829 u23 23),Z6760,(R Z2829 u23 23),(R Z2829 u23 23)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3876,(R Z7571 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 (R u20 Z1199 20) 24),(R Z5077 u96 96),(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2141,Z6087,Z2141,Z2141⟩,⟨(R Z3014 u106 106),Z6882,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4472 u96 96),Z7684,(R Z591 u44 44)⟩,⟨Z1370,(R Z5368 u96 96),Z1370,Z1370⟩,⟨(R u38 Z2365 38),(R Z6408 u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3194,(R Z7019 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z734 15),Z4756,(R Z7799 u104 104),(R u15 Z734 15)⟩,⟨Z1507,Z5628,Z1507,Z1507⟩,⟨(R u49 Z2550 49),Z6607,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,Z7149,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R Z7155 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),Z4765,Z7807,(R u79 Z743 79)⟩,⟨Z1512,Z5643,Z1512,Z1512⟩,⟨(R u113 Z2575 113),(R Z6623 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3688,Z7282,(R Z188 u84 84)⟩,⟨(R u20 Z986 20),Z4918,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 Z1926 38),(R Z5852 u106 106),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2846 127),Z6767,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R Z7582 u94 94),(R u1 Z426 1)⟩,⟨Z1236,Z5087,Z1236,Z1236⟩,⟨Z2146,(R Z6096 u118 118),Z2146,Z2146⟩,⟨(R u63 Z3019 63),Z6895,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4508,(R Z7689 u94 94),(R u108 Z601 108)⟩,⟨Z1383,Z5393,Z1383,Z1383⟩,⟨Z2378,(R Z6424 u104 104),Z2378,Z2378⟩,⟨Z3200,Z7031,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7184,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),Z4818,(R Z7838 u118 118),(R u15 Z764 15)⟩,⟨Z1629,(R Z5726 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6668 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R Z7343 u94 94),(R u65 Z239 65)⟩,⟨Z1074,Z4977,Z1074,Z1074⟩,⟨(R u38 Z1942 38),Z5872,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6811 u104 104),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z478,Z4044,(R Z7605 u104 104),Z478⟩,⟨Z1288,(R Z5144 u96 96),Z1288,Z1288⟩,⟨(R u108 Z2275 108),Z6156,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3082,Z6929,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z634 15),Z4628,(R (R Z7715 u94 94) u104 104),(R u15 Z634 15)⟩,⟨(R u20 Z1403 20),Z5416,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6488 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z7058,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7230,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4852 u96 96) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R Z5744 u96 96),Z1765,Z1765⟩,⟨(R u100 Z2687 100),Z6719,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z298 u102 102),Z3774,(R Z7382 u104 104),(R Z298 u102 102)⟩,⟨(R u24 Z1091 24),(R Z5008 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z6836 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4148 u96 96),(R (R Z7636 u94 94) u104 104),(R Z508 u106 106)⟩,⟨Z1304,Z5182,Z1304,Z1304⟩,⟨Z2328,Z6212,Z2328,Z2328⟩,⟨(R u108 Z3111 108),Z6974,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z690,Z4678,Z7742,Z690⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5541 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2517 49),Z6535,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3266 63),(R Z7105 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,Z7253,(R u65 Z127 65)⟩,⟨(R u87 Z962 87),(R Z4888 u106 106),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5832,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u38 Z2761 38),Z6742,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u24 Z365 24),Z3854,(R Z7446 u104 104),(R u24 Z365 24)⟩,⟨(R u87 Z1174 87),Z5045,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2107,Z6040,Z2107,Z2107⟩,⟨Z2990,(R Z6865 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),Z4412,(R Z7665 u118 118),(R u79 Z557 79)⟩,⟨(R Z1336 u94 94),Z5349,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2354,Z6272,Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z6997,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4733,Z7765,(R Z720 u94 94)⟩,⟨Z1493,Z5583,Z1493,Z1493⟩,⟨(R u113 Z2539 113),Z6568,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,(R Z7127 u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z7160,(R u65 Z20 65)⟩,⟨(R u79 Z748 79),Z4786,(R Z7817 u118 118),(R u79 Z748 79)⟩,⟨Z1516,(R Z5657 u96 96),Z1516,Z1516⟩,⟨Z2594,(R Z6632 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z206 1),Z3696,Z7291,(R u1 Z206 1)⟩,⟨(R u20 Z990 20),Z4939,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u38 Z1930 38),Z5856,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6772 u104 104),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3946 u106 106),Z7589,(R u65 Z441 65)⟩,⟨Z1264,Z5112,Z1264,Z1264⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨(R u63 Z3036 63),Z6900,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z605,(R (R Z4527 u96 96) u106 106),(R Z7694 u94 94),Z605⟩,⟨(R Z1390 u95 95),(R Z5401 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6444 u118 118),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3224 u118 118),(R Z7036 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R Z7191 u94 94),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),Z4824,(R Z7842 u118 118),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5731 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6695 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3756,Z7354,(R u38 Z267 38)⟩,⟨(R u24 Z1079 24),Z4987,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨Z2912,(R Z6816 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z483,Z4076,(R Z7614 u104 104),Z483⟩,⟨Z1292,Z5166,Z1292,Z1292⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6168,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3095 u44 44),(R Z6939 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4644,(R (R Z7728 u94 94) u118 118),(R u79 Z648 79)⟩,⟨Z1407,Z5518,Z1407,Z1407⟩,⟨(R Z2476 u44 44),(R Z6496 u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3249 127),Z7067,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R Z7236 u118 118),(R u65 Z71 65)⟩,⟨(R u20 Z875 20),(R Z4856 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1789 u36 36),(R Z5750 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6724 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3814,Z7396,(R u15 Z315 15)⟩,⟨Z1095,Z5030,Z1095,Z1095⟩,⟨Z2038,Z6008,Z2038,Z2038⟩,⟨Z2965,(R Z6841 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4176,(R (R Z7641 u94 94) u118 118),Z512⟩,⟨Z1308,Z5188,Z1308,Z1308⟩,⟨Z2339,(R Z6228 u118 118),Z2339,Z2339⟩,⟨Z3115,(R Z6980 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z694,Z4692,Z7747,Z694⟩,⟨(R (R Z1445 u84 84) u96 96),Z5564,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2526 113),Z6540,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R Z7111 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R Z7258 u104 104),Z139⟩,⟨(R u20 Z974 20),Z4894,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1871,(R Z5838 u106 106),Z1871,Z1871⟩,⟨(R u38 Z2773 38),Z6748,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z375,Z3863,(R Z7451 u118 118),Z375⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5051,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2122,Z6063,Z2122,Z2122⟩,⟨Z2998,Z6870,Z2998,Z2998⟩⟩,⟨⟨Z568,(R Z4444 u106 106),(R Z7670 u104 104),Z568⟩,⟨(R Z1340 u94 94),Z5359,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2358,(R Z6308 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z7009 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4743,(R Z7769 u104 104),(R u15 Z726 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5587 u96 96),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2543 49),Z6580,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,Z7133,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7169,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R Z4792 u106 106),(R Z7822 u104 104),(R u79 Z755 79)⟩,⟨Z1523,(R Z5662 u96 96),Z1523,Z1523⟩,⟨(R u49 Z2598 49),(R (R Z6647 u104 104) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3704,Z7322,(R u65 Z221 65)⟩,⟨Z1048,Z4949,Z1048,Z1048⟩,⟨(R u38 Z1934 38),Z5861,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u24 Z2866 24),(R Z6777 u118 118),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4008 u96 96),Z7594,(R u65 Z450 65)⟩,⟨Z1271,(R Z5120 u106 106),Z1271,Z1271⟩,⟨(R u108 Z2217 108),Z6131,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3051 127),Z6907,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4536 u96 96),(R (R Z7705 u94 94) u104 104),(R u108 Z610 108)⟩,⟨Z1395,Z5407,Z1395,Z1395⟩,⟨(R (R Z2400 u102 102) u106 106),Z6456,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7043,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,Z7215,(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z4836,(R Z7852 u118 118),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5736 u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2654 20),(R Z6704 u118 118),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z284,Z3761,(R Z7360 u118 118),Z284⟩,⟨Z1083,(R Z4991 u96 96),Z1083,Z1083⟩,⟨Z1989,Z5964,Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R Z6822 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z488,Z4098,(R Z7621 u118 118),Z488⟩,⟨Z1296,(R Z5174 u106 106),Z1296,Z1296⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6192 u94 94),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3100 108),Z6961,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4656 u106 106),(R (R Z7732 u94 94) u118 118),(R u79 Z659 79)⟩,⟨(R u20 Z1411 20),Z5529,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u108 Z2492 108),(R (R Z6508 u94 94) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3254 127),Z7078,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R (R Z7241 u94 94) u104 104),(R u1 Z91 1)⟩,⟨(R Z911 u84 84),Z4877,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1799 100),(R Z5818 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),Z6730,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3828,(R Z7423 u94 94),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5036 u106 106),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u38 Z2045 38),(R Z6024 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2977,(R Z6846 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z539 79),(R Z4272 u96 96),Z7646,(R u79 Z539 79)⟩,⟨Z1322,(R Z5329 u96 96),Z1322,Z1322⟩,⟨Z2345,Z6244,Z2345,Z2345⟩,⟨Z3124,(R Z6986 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z702,Z4708,(R (R Z7752 u104 104) u118 118),Z702⟩,⟨Z1453,(R Z5569 u106 106),Z1453,Z1453⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R Z7116 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3647,Z7269,(R Z163 u36 36)⟩,⟨(R u20 Z978 20),Z4901,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1911,(R Z5842 u106 106),Z1911,Z1911⟩,⟨(R u63 Z2811 63),Z6754,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3873,(R Z7473 u104 104),(R Z401 u104 104)⟩,⟨(R u24 (R u20 Z1195 20) 24),Z5056,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨(R Z2133 u106 106),(R Z6075 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3009,(R Z6879 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z588 u44 44),Z4460,Z7677,(R Z588 u44 44)⟩,⟨Z1364,(R Z5365 u96 96),Z1364,Z1364⟩,⟨(R u38 Z2362 38),Z6404,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3184,Z7015,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z731 15),Z4749,(R Z7781 u104 104),(R u15 Z731 15)⟩,⟨Z1503,(R Z5606 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z6600,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z7145 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,Z7176,(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4797,(R (R Z7830 u104 104) u118 118),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5704,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6660,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7336 u104 104),(R u65 Z232 65)⟩,⟨Z1057,(R Z4968 u96 96),Z1057,Z1057⟩,⟨(R u38 Z1938 38),Z5865,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u24 Z2878 24),Z6792,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z462,Z4034,(R Z7598 u104 104),Z462⟩,⟨Z1283,Z5136,Z1283,Z1283⟩,⟨(R u108 Z2224 108),Z6140,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3062 127),Z6914,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4548 u96 96),(R (R Z7710 u94 94) u118 118),(R u15 Z621 15)⟩,⟨(R u20 Z1399 20),Z5412,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6468 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z7050,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z7225 u118 118),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4846,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1730 38),(R Z5740 u96 96),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2678,(R Z6712 u118 118),Z2678,Z2678⟩⟩,⟨⟨Z294,Z3765,Z7374,Z294⟩,⟨(R u24 Z1087 24),(R Z5004 u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2019,(R Z5987 u94 94),Z2019,Z2019⟩,⟨(R u113 Z2946 113),(R Z6829 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z499,Z4116,Z7631,Z499⟩,⟨Z1300,Z5178,Z1300,Z1300⟩,⟨Z2318,Z6200,Z2318,Z2318⟩,⟨(R u108 Z3107 108),(R Z6969 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z677,(R Z4668 u106 106),Z7737,Z677⟩,⟨Z1423,(R Z5536 u96 96),Z1423,Z1423⟩,⟨(R u49 Z2511 49),(R (R Z6525 u94 94) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z7097,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R Z7247 u94 94),(R u65 Z116 65)⟩,⟨Z915,Z4881,Z915,Z915⟩,⟨(R u100 Z1847 100),Z5824,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),Z6736,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3842,(R Z7441 u94 94),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5041 u106 106),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2084,Z6031,Z2084,Z2084⟩,⟨Z2986,Z6860,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),Z4308,Z7651,(R u79 Z550 79)⟩,⟨Z1329,Z5339,Z1329,Z1329⟩,⟨(R u38 Z2350 38),Z6256,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3151 127),(R Z6991 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z710,Z4720,(R Z7757 u118 118),Z710⟩,⟨Z1471,Z5577,Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R Z6561 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z178,Z3675,(R Z7275 u104 104),Z178⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z4910 u96 96),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R Z1920 u102 102),(R Z5847 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),Z6761,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3878,Z7577,Z406⟩,⟨(R u24 (R u20 Z1200 20) 24),(R Z5081 u106 106),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2142,Z6088,Z2142,Z2142⟩,⟨(R Z3015 u106 106),(R Z6883 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z593,Z4484,(R Z7685 u118 118),Z593⟩,⟨Z1371,(R Z5369 u96 96),Z1371,Z1371⟩,⟨(R u38 Z2366 38),Z6411,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3195,(R (R Z7020 u104 104) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z735 15),(R Z4757 u96 96),(R Z7800 u104 104),(R u15 Z735 15)⟩,⟨Z1508,(R Z5634 u106 106),Z1508,Z1508⟩,⟨(R u49 Z2551 49),Z6615,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z7150 u118 118),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35331 ok35331)
