import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s30333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 103361341259788) (lf 57349)) (node (lf 10805813393) (lf 9150269686876188377104) (lf 10805813393) (lf 10805813393)) (node (lf 13490495621) (lf 100059853537324) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 1004393987374891044) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740061028098481635332) (lf 3473761) (lf 9003001981259928535060) (lf 9740061028098481635332)) (node (lf 8633913991695749628042) (lf 819738698689380376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 9150566944242804670516) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 1098983323848310826) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570224147) (lf 878300893584719896) (lf 846767996659007526) (lf 5570224147)) (node (lf 33538661720085) (lf 9298275989428408090648) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761481) (lf 1080977173689270350) (lf 1761481) (lf 1761481)) (node (lf 17249018089) (lf 115455969452114) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107144219) (lf 837765199141748782) (lf 9003056058540317540434) (lf 6107144219)) (node (lf 102816351084699) (lf 131948911886376) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 990866690986729480) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 8117369107938839773192) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335431) (lf 3408193) (lf 1098999263142838284) (lf 1335431)) (node (lf 24741763391493) (lf 112159850233872) (lf 24741763391493) (lf 24741763391493)) (node (lf 127008023109831) (lf 136347495432236) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404873) (lf 945860936114782244) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3195245) (lf 7748398213060121411620) (lf 1006739467)) (node (lf 61026049810447) (lf 9150395792063801491480) (lf 61026049810447) (lf 61026049810447)) (node (lf 7584096273) (lf 9150593966940080570422) (lf 7584096273) (lf 7584096273)) (node (lf 16443662547) (lf 1004410481660166204) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836931263069331474) (lf 878301993364799516) (lf 9002893906963499352106) (lf 10182836931263069331474)) (node (lf 1098981675319574676) (lf 112160655376412) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1794139) (lf 1080977173957705806) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 134155384815724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143888187405) (lf 927841589735833654) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 1135007169977434152) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 105014769303564) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 9002920909869565952008) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 9002758786880050085908) (lf 4630683653)) (node (lf 56628003266567) (lf 1135019265948090384) (lf 56628003266567) (lf 56628003266567)) (node (lf 128106595131529) (lf 1008919572671741996) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 860285396503117862) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887652990688889487364) (lf 3342709) (lf 7453367401470543560740) (lf 9887652990688889487364)) (node (lf 16107552912) (lf 927825091357048856) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 123158724870208) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 1004418178778546244) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147925125) (lf 10939269160) (lf 8560172059089269456956) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 8855446079352376918102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 6567707497755597504520) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 990895282853224596) (lf 13691846851) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100905971869) (lf 119860189937704) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925315) (lf 127556167467020) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 81371108376588) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79187223900077411688054791) (lf 3293523) (lf 8560136008302017871892) (lf 79187223900077411688054791)) (node (lf 57727112241161) (lf 9297861658262689251352) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 109963242897460) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211047) (lf 122606687453222) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 89619861667856) (lf 990882085223497764) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 1080976070956417048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482309) (lf 1117012562409111616) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 1044957722384859206) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 10939269164) (lf 891820485607211076) (lf 14429905047)) (node (lf 8120606745) (lf 981896879422521372) (lf 8120606745) (lf 8120606745)) (node (lf 16980353243) (lf 666607515869544456) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 8117306057544056471560) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 1135020366734786638) (lf 1826967) (lf 1826967)) (node (lf 565315) (lf 1008926169741606952) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1004406080929234964) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 909818389160312844) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3359023) (lf 107759387836428) (lf 90119)) (node (lf 15100813457) (lf 79167790317584) (lf 15100813457) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 1008906378532012076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 801730900001177636) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499207) (lf 3162467) (lf 6272640672762163413028) (lf 110510650499207)) (node (lf 33538124898317) (lf 981868287690637336) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644899552838074382) (lf 837769590544482358) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577380161132323242088) (lf 882810542271004722) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 107212584779800) (lf 8560280133385698639910) (lf 10134659219)) (node (lf 103915996995749) (lf 85766202261532) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101255833) (lf 1008923977697722454) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 1044956066809110620) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 1008901984982138926) (lf 1099005860212736104) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 819754091852234792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 74774039224328) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 7453331357280361742344) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597579) (lf 3522881) (lf 6272631656766815633428) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 927851484065415184) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 119860189937708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 990882084351082532) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885902347) (lf 3211631) (lf 9002776810074652622884) (lf 2885902347)) (node (lf 11745452199) (lf 918834389742698520) (lf 11745452199) (lf 11745452199)) (node (lf 1513271053890732048) (lf 1008908577555349562) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16309182643) (lf 1004423675799896124) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 112163273539612) (lf 1044928579286925354) (lf 86321931657363)) (node (lf 1499191) (lf 1134992876326191132) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 1117010369023246422) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558125) (lf 765686706262343688) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569877) (lf 1135007172595253302) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 13422297128) (lf 35738221977629) (lf 35738221977629)) (node (lf 876579) (lf 105015977410572) (lf 876579) (lf 876579)) (node (lf 3285391) (lf 8560280116893024223240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 8560054943508725055508) (lf 13221568645)) (node (lf 100617059360903) (lf 8855401004873196158992) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 1135043453861691436) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 882810541465698342) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3219847) (lf 7453376408669798318116) (lf 1171471)) (node (lf 63225878454323) (lf 1116976278525181976) (lf 63225878454323) (lf 63225878454323)) (node (lf 1728661) (lf 113263388508224) (lf 1728661) (lf 1728661)) (node (lf 16712114357) (lf 1044957722250641476) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 13423370280) (lf 9002902924058358759484) (lf 5838675991)) (node (lf 8120623157) (lf 112160655540252) (lf 8120623157) (lf 8120623157)) (node (lf 68725718605853) (lf 9298276025712291807322) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975676) (lf 7748299118475156291592) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572614215221262) (lf 138551888470140) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551150198940) (lf 138551887888424) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 7248535564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 846766893925957644) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 8560172037099036901396) (lf 13355786375)) (node (lf 7046766601) (lf 837753097467265048) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478159274122) (lf 112163609280564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 1004400584847409194) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 109960826740752) (lf 1098968476817391652) (lf 9346855575561)) (node (lf 3557187605) (lf 9150512885654113337368) (lf 3557187605) (lf 3557187605)) (node (lf 1098999269451923604) (lf 1135039055815114816) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880247) (lf 1099000917913403462) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677893641) (lf 113260637044780) (lf 9003056050843736145988) (lf 1677893641)) (node (lf 8120508441) (lf 7896134290838605381660) (lf 8120508441) (lf 8120508441)) (node (lf 15101305037) (lf 738665112055087112) (lf 15101305037) (lf 15101305037)) (node (lf 2056439) (lf 6936723444023752441864) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 1117012567442522202) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 1117015860944044072) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1004413777510744084) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 882798990016725004) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 1098987168514752524) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1116971880478474256) (lf 352291) (lf 352291)) (node (lf 56630687883271) (lf 112162668757036) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 1004406082002976804) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110511187435657) (lf 3342691) (lf 7453232293481722200100) (lf 110511187435657)) (node (lf 59927477723173) (lf 1134990677302935576) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998051014) (lf 1008906378532094006) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 1004413779524010034) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 1008895936929988632) (lf 8560090984400371990570) (lf 12013723795)) (node (lf 134702322573477) (lf 1080949679992406044) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843401) (lf 1117012567778066522) (lf 1843401) (lf 1843401)) (node (lf 16980599019) (lf 1098999263142862940) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 107214463828020) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 1116991671687872552) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1099000913752653832) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 846751503984590856) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3227973) (lf 8117306064141126238228) (lf 872488965)) (node (lf 125356406513826) (lf 1080973871396290576) (lf 125356406513826) (lf 125356406513826)) (node (lf 13490512069) (lf 138551887888428) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621465800) (lf 105014367191076) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11476885643) (lf 3457393) (lf 801730900873592868) (lf 11476885643)) (node (lf 16040452263) (lf 8855256894083166552088) (lf 16040452263) (lf 16040452263)) (node (lf 63227757748243) (lf 1135017069743407162) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724918087124272316468) (lf 103361341546556) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 86321931657349) (lf 1008913529384468508) (lf 8560172053591711318066) (lf 86321931657349)) (node (lf 100617327796375) (lf 8264952078723155656732) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 1117015866581385312) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 909801896485683208) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730843) (lf 1116994973108994106) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 119852807749672) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 122608834625548) (lf 1990885) (lf 1990885)) (node (lf 3408135) (lf 9003056017858387312648) (lf 3408135) (lf 3408135)))) (node (node (node (lf 882795696851320965) (lf 3244369) (lf 8117369114535909539860) (lf 882795696851320965)) (node (lf 1035927981531652258) (lf 6715317487938654404632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328519691862294538) (lf 1116988373153087534) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930605) (lf 909832139229970470) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723143) (lf 3441021) (lf 891802893421166628) (lf 5301723143)) (node (lf 100617462112403) (lf 1008916277895102488) (lf 100617462112403) (lf 100617462112403)) (node (lf 14161584277) (lf 131955086458944) (lf 14161584277) (lf 14161584277)) (node (lf 16443547829) (lf 1098986074036666436) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893331) (lf 131952334995496) (lf 8560235109484052758588) (lf 10268893331)) (node (lf 3691323417) (lf 1134992876326354972) (lf 3691323417) (lf 3691323417)) (node (lf 12839492374438441861148) (lf 105014501302310) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609204125884) (lf 6125057697579801018376) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1564833) (lf 123158994116704) (lf 1564833) (lf 1564833)) (node (lf 532543) (lf 131955086458920) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 134155384815628) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 945846087204503564) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 9002902902068126203924) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 927825091356852248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13758972100) (lf 1117002670831239220) (lf 13758972100) (lf 13758972100)) (node (lf 16175194343) (lf 1004411579963850794) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 1008895936393117712) (lf 8560054953404329705510) (lf 2214731789)) (node (lf 64324987412517) (lf 8855401009271242670104) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672326) (lf 119860459274330) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9150697582724241866934) (lf 1044957722653294666) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893321) (lf 123156241842220) (lf 1044943972449714246) (lf 10268893321)) (node (lf 67623924949035) (lf 98959536521256) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890863261) (lf 1004400582565707784) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023663) (lf 6936741458422261956616) (lf 2023663) (lf 2023663))) (node (node (lf 6509830173) (lf 1135030262339436640) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 1135043453861691432) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1044916484390510612) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 1098971775351734284) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1044950569250865164) (lf 1335429)) (node (lf 1400995) (lf 1116971880478507024) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 13422297132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 891817740586237988) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 900803497552822404) (lf 3309929) (lf 6567806592340562624548) (lf 900803497552822404)) (node (lf 11068532865973856059404) (lf 900818891721572376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8781650092016033906830) (lf 112163609296950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 97863783407666) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161436819) (lf 89620667007004) (lf 846770195682263082) (lf 14161436819)) (node (lf 134702859460757) (lf 819740897712635932) (lf 134702859460757) (lf 134702859460757)) (node (lf 1646745) (lf 1135030264822464608) (lf 1646745) (lf 1646745)) (node (lf 16846315707) (lf 1099005860212703327) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 1135014320561684532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 927841584031383592) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821469) (lf 90166329114636) (lf 17248821469) (lf 17248821469)) (node (lf 17249018097) (lf 8117459179931387346952) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 6272640663966070390804) (lf 1409392645)) (node (lf 1368103) (lf 981896878617214992) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 123158993305644) (lf 13490512009) (lf 13490512009)) (node (lf 8255283307) (lf 1098968476817285156) (lf 8255283307) (lf 8255283307))) (node (node (lf 24740152582155) (lf 3178869) (lf 8560136017098110894116) (lf 24740152582155)) (node (lf 1425552) (lf 900822190256504856) (lf 1425552) (lf 1425552)) (node (lf 12470512453668770955282) (lf 9298167921729048674362) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905641320629) (lf 1004411581708681284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268876933) (lf 2953117731) (lf 9003001997752602951730) (lf 10268876933)) (node (lf 855784546461073558) (lf 9150404801462079504412) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675210) (lf 9150548944137946316878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 74774038544392) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990879889489084564) (lf 113260637044800) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570745373) (lf 138546787123240) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 115455096930316) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 765693303332175884) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 7305757411287486660628) (lf 4764803079)) (node (lf 22542605918217) (lf 918820096091324440) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 9150404814656219037748) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429788193594314407980) (lf 990896932522786854) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745239183) (lf 3408255) (lf 8117513238520078680100) (lf 11745239183)) (node (lf 6863008549520194945170) (lf 927853683625541656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810581) (lf 1008919572671742016) (lf 1810581) (lf 1810581)) (node (lf 8121147479) (lf 945864779774967878) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 98966985670700) (lf 9003002003250161090620) (lf 12282159251)) (node (lf 4362510361) (lf 1008916278163537948) (lf 4362510361) (lf 4362510361)) (node (lf 123709890977997) (lf 127558314950719) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 7231862342004387381256) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 138552156905596) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 1117005965339246632) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 1004393986301149204) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 765703198936973324) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 8560235087493820203028) (lf 22541666230281)) (node (lf 837765199679471754) (lf 1080947480969150488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1117004869854494772) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1044957720505810986) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170760) (lf 89620398538776) (lf 9002812839971183280166) (lf 87970662170760)) (node (lf 7852236853) (lf 9298140881439586730008) (lf 7852236853) (lf 7852236853)) (node (lf 16577650887) (lf 138552156946556) (lf 16577650887) (lf 16577650887)) (node (lf 8121131113) (lf 990907373118521426) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805780617) (lf 136347495456812) (lf 1044946171472969802) (lf 10805780617)) (node (lf 103916399648923) (lf 13422133288) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353181) (lf 1004411577682149384) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 765686710691774472) (lf 1958079) (lf 1958079))) (node (node (lf 4362346513) (lf 684626311150501904) (lf 4362346513) (lf 4362346513)) (node (lf 1459221259480481796) (lf 109963242799148) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 1098983322371915796) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 891816085010481164) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 1098981670956531724) (lf 90117)) (node (lf 15100813469) (lf 9297843639466133225488) (lf 15100813469) (lf 15100813469)) (node (lf 15369609413) (lf 109963377033260) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 860280998322323492) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740061028098951421958) (lf 3490145) (lf 1044916484659019796) (lf 9740061028098951421958)) (node (lf 33538124898341) (lf 83567179038744) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302181903) (lf 9150593965840568942644) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 1098971775352168490) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 819744752580083736) (lf 8560172046994641551398) (lf 5570256915)) (node (lf 64325524299813) (lf 85764860084252) (lf 64325524299813) (lf 64325524299813)) (node (lf 2040023) (lf 1117005970708299854) (lf 2040023) (lf 2040023)) (node (lf 1153058410315284712) (lf 122609640243282) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3959644179) (lf 95668450885678) (lf 1098993765584830546) (lf 3959644179)) (node (lf 138001260109995) (lf 136347495268392) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 1004423672310235144) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 9002812823478508863496) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597575) (lf 3440961) (lf 127550597431308) (lf 1597575)) (node (lf 55528357437477) (lf 1008885487811166224) (lf 55528357437477) (lf 55528357437477)) (node (lf 118211393151111) (lf 138546787123244) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 945846088077295652) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885787659) (lf 3244397) (lf 8117333094534983532580) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 9297969744653746339864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 184725470445646) (lf 109963645550650) (lf 184725470445646) (lf 184725470445646)) (node (lf 16443662515) (lf 1004411581171810364) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836929063844724740) (lf 837759151358033948) (lf 8560181056392919564330) (lf 10182836929063844724740)) (node (lf 1098977826827436180) (lf 981870486713892892) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51133398278219) (lf 1117005970976735310) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 666607512983797768) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521677) (lf 981884785264377910) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 102258876825640) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 122606955347980) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 8117513223126915891208) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 6567806583544469602324) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 7896134284241535614992) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15638012041) (lf 981902372551442476) (lf 15638012041) (lf 15638012041)) (node (lf 7181262891) (lf 1004400584578973734) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997286160605194) (lf 3252619) (lf 8560172045895129923620) (lf 9887652997286160605194)) (node (lf 1966224) (lf 981868287690801176) (lf 1966224) (lf 1966224)) (node (lf 1810643) (lf 131954818023488) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 990899676537126980) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6641530511650192507012) (lf 13086752808) (lf 882808888305942588) (lf 6641530511650192507012)) (node (lf 4362526773) (lf 9150422815860589019164) (lf 4362526773) (lf 4362526773)) (node (lf 1810525) (lf 9150593984532266614870) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 6936642379230459625480) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270363) (lf 123158725419104) (lf 270363) (lf 270363)) (node (lf 103916332548252) (lf 123158724870184) (lf 103916332548252) (lf 103916332548252)) (node (lf 1925283) (lf 127550328922124) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 1098959680723648524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 846758101054357524) (lf 9597689991)) (node (lf 2751766537) (lf 83565836828696) (lf 2751766537) (lf 2751766537)) (node (lf 8043708269824413548682) (lf 112162266153012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 1098983323579875366) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 89619861700624) (lf 9003001990056021557284) (lf 13892706439)) (node (lf 1482805) (lf 1117004867975446552) (lf 1482805) (lf 1482805)) (node (lf 14832672917) (lf 1135026961187029056) (lf 14832672917) (lf 14832672917)) (node (lf 16712130775) (lf 108858899685446) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026202252887867526) (lf 13423108140) (lf 909834884116725828) (lf 7896026202252887867526)) (node (lf 4362412057) (lf 1008918477186793500) (lf 4362412057) (lf 4362412057)) (node (lf 14832853149) (lf 666607518017028104) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 8560027915313891016712) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 1008923975214694486) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 1080983764853276712) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 882786897200971796) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 1044926379994693644) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 909835981346619404) (lf 155655)) (node (lf 1008894837687255184) (lf 79169132494864) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1630279) (lf 1116992771199516716) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1004400584444756004) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370119) (lf 3228003) (lf 6936723459416915230756) (lf 110511187370119)) (node (lf 59927477723179) (lf 1008889885857513496) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717255) (lf 109963377115190) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194345) (lf 882803389875388466) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403094675) (lf 112161126023192) (lf 990883184735125542) (lf 10403094675)) (node (lf 103915996995733) (lf 109961632088092) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711868617) (lf 1080981571735781462) (lf 16711868617) (lf 16711868617)) (node (lf 8255266907) (lf 1044957723861254236) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550643867) (lf 1135002774548742190) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 98960341893160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 122604674187272) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 7748479262460251439112) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3547567) (lf 6567779561946705330196) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 963880281084444688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486430125394151096454) (lf 123158724870188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465828) (lf 1004423674189283364) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033517067) (lf 3285391) (lf 6936777502612443775012) (lf 5033517067)) (node (lf 11745452175) (lf 7600878297068635340824) (lf 11745452175) (lf 11745452175)) (node (lf 184725470445584) (lf 1116994970222854202) (lf 184725470445584) (lf 184725470445584)) (node (lf 2007157) (lf 1044938474623066172) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 927848736091652124) (lf 9003056036550084984874) (lf 99516071190675)) (node (lf 3691405351) (lf 6862999529118679597084) (lf 3691405351) (lf 3691405351)) (node (lf 67626072694859) (lf 1008926176989413466) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889492573) (lf 846751500762972168) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384569869) (lf 102265520652346) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 13690732584) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 107764957872140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 990866692060708872) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 765693307761541140) (lf 11074183301)) (node (lf 127005875364007) (lf 702645107438092312) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 9150395804158429397038) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 882796792805621798) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3375485) (lf 7748524313849688014884) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 1134990677303099416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482323) (lf 117661435084864) (lf 16443482323) (lf 16443482323)) (node (lf 16980549861) (lf 107764958199876) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838659603) (lf 13691543592) (lf 8560199080687033729084) (lf 5838659603)) (node (lf 4362526761) (lf 981870486714056732) (lf 4362526761) (lf 4362526761)) (node (lf 68725987057693) (lf 9298276029010826690656) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 8117233999950018412552) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319067) (lf 113263389204558) (lf 1319067) (lf 1319067)) (node (lf 1135011022429913244) (lf 113263388508200) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 14966161420) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 882795691481792524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 9002893894868871446548) (lf 11208351879)) (node (lf 1400875) (lf 83567179005976) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 927851486481334324) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 860290894329774122) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 109962102702096) (lf 6936741474914936373286) (lf 1140973581)) (node (lf 7852171315) (lf 9298086838244058185752) (lf 7852171315) (lf 7852171315)) (node (lf 1761367) (lf 1135043453861691456) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1004418179181199434) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330320810210796666888) (lf 117658683621420) (lf 1098986069003436100) (lf 10330320810210796666888)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 1004392885984198664) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 8117315064743311228936) (lf 2056431) (lf 2056431))) (node (node (lf 2214830105) (lf 1135026965952036954) (lf 2214830105) (lf 2214830105)) (node (lf 1630403) (lf 1135030259721961512) (lf 1630403) (lf 1630403)) (node (lf 1099005867796758692) (lf 1004418175557320724) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522847) (lf 891806189405683724) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 1044946171204288524) (lf 1106053)) (node (lf 417827) (lf 1134986279256391696) (lf 417827) (lf 417827)) (node (lf 12027736550504854511682) (lf 1008908577555300396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 882810541331480612) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 684626317392527492) (lf 3178857) (lf 8117315080136474017828) (lf 684626317392527492)) (node (lf 59926403915789) (lf 9150368770466037219352) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 1080963973643763766) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986913395) (lf 1004418177570586674) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 1008913529116033048) (lf 9002812842170206535722) (lf 14161207443)) (node (lf 134702322573461) (lf 1116978477548240924) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040033) (lf 1135026966287581274) (lf 2040033) (lf 2040033)) (node (lf 16980599003) (lf 1099000919389798492) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 1008913530995081268) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 100059853537320) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838173) (lf 105013292728332) (lf 8657838173) (lf 8657838173)) (node (lf 17249050873) (lf 9002857859474782650376) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 125355399856260) (lf 1117002668415320080) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147973) (lf 113263388508204) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449416) (lf 90167202013220) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13624369291) (lf 3482023) (lf 9002812838871671652388) (lf 13624369291)) (node (lf 131403384938639) (lf 9150404799263056248856) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512453668972421186) (lf 8265069188806141919290) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936101522781798452) (lf 122608163848252) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516339658901) (lf 1116999920441557020) (lf 9002893911361545863218) (lf 99516339658901)) (node (lf 135801968418983) (lf 9150395794262824747036) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 1135030265090900064) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 945830694041518088) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719763613) (lf 1116999922454822970) (lf 121508719763613) (lf 121508719763613)) (node (lf 33538661785629) (lf 123151745286184) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876163) (lf 111063492804620) (lf 1876163) (lf 1876163)) (node (lf 3457287) (lf 1098953083654602760) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1105927) (lf 3260753) (lf 8560090972305744085012) (lf 1105927)) (node (lf 1035923583015338118) (lf 6862891440528599253016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 112163609231406) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792429613) (lf 1004413778718703654) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5301985295) (lf 3506557) (lf 9002902910864219226148) (lf 5301985295)) (node (lf 133602945179827) (lf 1080973871933161496) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443400341) (lf 136353133035584) (lf 16443400341) (lf 16443400341)) (node (lf 9298276040563618513076) (lf 1098986069003329604) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10268893319) (lf 136350381572136) (lf 945859283089244220) (lf 10268893319)) (node (lf 8120623145) (lf 112163609083932) (lf 8120623145) (lf 8120623145)) (node (lf 1567320846287716380) (lf 122609103093823) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056879) (lf 6272631650169745866760) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 131955086876784) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 136353133035560) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 738671709124853780) (lf 7047258149) (lf 7047258149)) (node (lf 3227925) (lf 1044925280483049484) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 8117477200926966628372) (lf 13356032135)) (node (lf 102816082649227) (lf 963853888912687128) (lf 102816082649227) (lf 102816082649227)) (node (lf 14765629642) (lf 1135017069340753972) (lf 14765629642) (lf 14765629642)) (node (lf 16175194319) (lf 1004418177033715754) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 1080953530431176720) (lf 765703203366191142) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 9150548914451132366872) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 123158994157664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 111057922941002) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 131952334995500) (lf 8117513259410799607882) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 100059182366760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 1004406080123928584) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 7305676339897124077576) (lf 2023647) (lf 2023647))) (node (node (lf 2214797329) (lf 1135030264486920288) (lf 2214797329) (lf 2214797329)) (node (lf 178127595151426) (lf 819754091852234796) (lf 178127595151426) (lf 178127595151426)) (node (lf 7047274535) (lf 1044957719029415956) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 1044932977064558604) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 115455969345548) (lf 1597573)) (node (lf 1466531) (lf 900818891184701456) (lf 1466531) (lf 1466531)) (node (lf 118211393167559) (lf 13690732588) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044840) (lf 1004411579561197604) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 900803498022609030) (lf 3342697) (lf 6936741473815424745508) (lf 900803498022609030)) (node (lf 1433647) (lf 918833290231054360) (lf 1433647) (lf 1433647)) (node (lf 7584096335) (lf 1117002670965456950) (lf 7584096335) (lf 7584096335)) (node (lf 8255332403) (lf 122607492759602) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 107212853051420) (lf 7305793452179133595690) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 837755296490553372) (lf 134702322458773) (lf 134702322458773)) (node (lf 2039961) (lf 1117024662405972080) (lf 2039961) (lf 2039961)) (node (lf 16846250203) (lf 1099005867393450088) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 837769597188259894) (lf 1286173) (lf 1286173)) (node (lf 33539064504365) (lf 1008906378532012072) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564941984) (lf 122606552645644) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 891787500258377736) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 6936723450620822208532) (lf 2483134469)) (node (lf 30239724216359) (lf 1008918476381487120) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 131955086458924) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742795) (lf 1099000915631702052) (lf 7315742795) (lf 7315742795))) (node (node (lf 24740957888523) (lf 3195253) (lf 846766897147379748) (lf 24740957888523)) (node (lf 1966254) (lf 9150422813661565763608) (lf 1966254) (lf 1966254)) (node (lf 14698602707) (lf 9298276008120105762874) (lf 14698602707) (lf 14698602707)) (node (lf 16980549875) (lf 909834883244310596) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147957909) (lf 10939105320) (lf 9003056040948131495986) (lf 12147957909)) (node (lf 1107989974220161190) (lf 837755296893321244) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191345281055680184474) (lf 8265123242996786741326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1098953083653816328) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939732) (lf 136352529055808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399665309) (lf 13691846696) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892547) (lf 122609640030220) (lf 1892547) (lf 1892547)) (node (lf 3260681) (lf 846758097832804364) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 7453331363877431509012) (lf 4764852231)) (node (lf 57727112241189) (lf 8043483061248158040088) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221707) (lf 837768491032854580) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788191944845590572) (lf 1004423674323501094) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892722831) (lf 3473791) (lf 8560235096289913225252) (lf 13892722831)) (node (lf 8929061901273753084066) (lf 963882480644571160) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007237) (lf 1117005965339246656) (lf 2007237) (lf 2007237)) (node (lf 8121147447) (lf 1004418178912763974) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 107214463729708) (lf 1044938474891575356) (lf 14429642899)) (node (lf 8120705077) (lf 1080973872201596956) (lf 8120705077) (lf 8120705077)) (node (lf 139103322218715) (lf 12818677855) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 7305649318299359805448) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 1008919577168183374) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 1135020364117164072) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1004396185324437524) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 846767993437601804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 945837292856688660) (lf 79790579942186610048679940)) (node (lf 1053944579064422562) (lf 1116976278524985368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302214727) (lf 1135019268364009524) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 105014769844266) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 107212584583192) (lf 7231970444888118886438) (lf 1204243)) (node (lf 3557072917) (lf 9150593950447406153752) (lf 3557072917) (lf 3557072917)) (node (lf 14430036119) (lf 963883583377424462) (lf 14430036119) (lf 14430036119)) (node (lf 16712130793) (lf 1004423677276291154) (lf 16712130793) (lf 16712130793))) (node (node (lf 720660063086346376) (lf 136352529055788) (lf 8560280157574954451026) (lf 720660063086346376)) (node (lf 138001394393267) (lf 13690568744) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053652125) (lf 1004413776705437704) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445859000902036996286) (lf 9002776794681489833992) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830161) (lf 684626312492679184) (lf 6509830161) (lf 6509830161)) (node (lf 1459221259480481796) (lf 1080962874132037676) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040927463) (lf 1098959680724262932) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 909830483788398604) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 891820483057057804) (lf 155653)) (node (lf 10805780625) (lf 900805697044971536) (lf 10805780625) (lf 10805780625)) (node (lf 13758931077) (lf 112162400288812) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 765702102982148132) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740061028098951421956) (lf 3514795) (lf 9003056024455457079316) (lf 9740061028098951421956)) (node (lf 24741897609229) (lf 109961363685400) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 9150666023434607001652) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211053) (lf 1099000916034355242) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570453523) (lf 837759151089598488) (lf 882796793678037030) (lf 5570453523)) (node (lf 64325524299797) (lf 783712100156768284) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761433) (lf 1135020369217814606) (lf 1761433) (lf 1761433)) (node (lf 2056315) (lf 1098993765584724050) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 109962841055278) (lf 1044956067077619804) (lf 6107389979)) (node (lf 138001260109979) (lf 138546786959400) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 1044909887320743944) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 7231970428395444469768) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3473729) (lf 1099005860212703244) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 1116971880478670864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127007486173319) (lf 13691846700) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789388489) (lf 1004418176631062564) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5033271307) (lf 3309933) (lf 8560054952304818077732) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 819738699360550936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 184724396556304) (lf 112162668806202) (lf 184724396556304) (lf 184724396556304)) (node (lf 16577880243) (lf 1004418178241675324) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 878304192388087836) (lf 891806191956049962) (lf 10182836931262867980292)) (node (lf 9002857884217955877012) (lf 1008892084880769052) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133398278171) (lf 981902380201885782) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084845) (lf 738665108095467528) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537050976269) (lf 1008906383028650038) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 109963645501480) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 105015306240012) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 945830695786921992) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 6936741465019331723284) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 8043708236831480463376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 1008923970718318636) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 109412288176133265261412394) (lf 860290894061338662) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 882795694166409252) (lf 9887652997285959254020)) (node (lf 1466419) (lf 1008889885857677336) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 136352864600128) (lf 1728709) (lf 1728709)) (node (lf 16712114405) (lf 1004423676336767044) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 13422100515) (lf 8560181066288524214332) (lf 1237015)) (node (lf 3691421737) (lf 9297996768450533867548) (lf 3691421737) (lf 3691421737)) (node (lf 68725987057755) (lf 8855446081551400173658) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224522429) (lf 7305577260705321746440) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778273) (lf 131954818441328) (lf 778273) (lf 778273)) (node (lf 138551150198964) (lf 131954818023464) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990851) (lf 127558314950668) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 747687700647411724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 9002857866071852417044) (lf 10134560903)) (node (lf 7046766629) (lf 810731499300388888) (lf 7046766629) (lf 7046766629)) (node (lf 8634004080183119200394) (lf 1116991671687970868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 1098969576328912934) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 837759150552727568) (lf 1044925280752042020) (lf 13892968591)) (node (lf 4094074931) (lf 1135019266484961304) (lf 4094074931) (lf 4094074931)) (node (lf 16443482261) (lf 1117015860944044096) (lf 16443482261) (lf 16443482261)) (node (lf 16712130743) (lf 122608834936902) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 13423370284) (lf 8560280149878373056580) (lf 1253401)) (node (lf 8120705065) (lf 1117004868243882012) (lf 8120705065) (lf 8120705065)) (node (lf 139103053766861) (lf 1004384089891045384) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105567) (lf 738665112927502344) (lf 2105567) (lf 2105567))) (node (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 1117012562409111592) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1004410478975811604) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 91266713174028) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 1044943972181000204) (lf 155659)) (node (lf 303139) (lf 109960826781712) (lf 303139) (lf 303139)) (node (lf 56630687948871) (lf 102258876825644) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 860290893927120932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432581) (lf 3260771) (lf 7231871364596804927524) (lf 84122371432581)) (node (lf 59926403964941) (lf 1080947480969183256) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 112162400370742) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952553) (lf 1004410480989077554) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 112163273506840) (lf 1044926380263669798) (lf 12013707411)) (node (lf 134702859460787) (lf 112160655343644) (lf 134702859460787) (lf 134702859460787)) (node (lf 14430052505) (lf 1008926176720978010) (lf 14430052505) (lf 14430052505)) (node (lf 8255135803) (lf 120953527591004) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 819754099167117364) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 109963242799144) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1098953083654234120) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 8117414143935113560072) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 6936714443421567451156) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 981894679593959440) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 131954818023468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 1044925280483532836) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476787339) (lf 3375473) (lf 8117369123332002562084) (lf 11476787339)) (node (lf 16040452267) (lf 8043600154838469885976) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1135009369000771642) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 1044957721713770556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268876947) (lf 963877533110681628) (lf 1098971775352274986) (lf 10268876947)) (node (lf 7986405427) (lf 810733699129049116) (lf 7986405427) (lf 7986405427)) (node (lf 104576584825608357357895706) (lf 1135026966556016730) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492541) (lf 882780298318807048) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85837127663781805736280084) (lf 112162669617210) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 113254932676648) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 107758515421196) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 9003001974662858768392) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 9002776801278559600660) (lf 13221666949)) (node (lf 127005875298439) (lf 702645107706527768) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175256455500754599946) (lf 9297969756748374245422) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 1004410480183771174) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3391869) (lf 8117459195324550135844) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 112163609051160) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832787605) (lf 119860458373184) (lf 14832787605) (lf 14832787605)) (node (lf 139104664461493) (lf 107759388057668) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659591) (lf 113260637044776) (lf 909830486070214716) (lf 5838659591)) (node (lf 4362526745) (lf 1008892084880932892) (lf 4362526745) (lf 4362526745)) (node (lf 1567320846489067610) (lf 122605479125012) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609606779068) (lf 666607518889443336) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319063) (lf 119860459233370) (lf 1319063) (lf 1319063)) (node (lf 138551150149788) (lf 119860458373160) (lf 138551150149788) (lf 138551150149788)) (node (lf 7315726437) (lf 134153237331980) (lf 7315726437) (lf 7315726437)) (node (lf 3424531) (lf 891802890870751244) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 8117459186528457113620) (lf 13355835527)) (node (lf 32438747504683) (lf 109961363652632) (lf 32438747504683) (lf 32438747504683)) (node (lf 120960038027460) (lf 1008916279774150708) (lf 120960038027460) (lf 120960038027460)) (node (lf 110620845065368920025317422) (lf 882798991828877354) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143082815497) (lf 927820693310300176) (lf 7231889380094826070054) (lf 18143082815497)) (node (lf 33538661834789) (lf 8043744270026546003992) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 113263389507662) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 1004423676739420234) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 119857706909740) (lf 909835983628353606) (lf 84122774184073)) (node (lf 33539064487979) (lf 9150593952646429409308) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304989) (lf 860278797419986952) (lf 15101304989) (lf 15101304989)) (node (lf 2056415) (lf 8560036922513145774088) (lf 2056415) (lf 2056415))) (node (node (lf 2214830097) (lf 1080987066810892384) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 1117024657037197352) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 990873288056496148) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1044928579017981964) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 111057922768908) (lf 1138821)) (node (lf 1351843) (lf 109960826814480) (lf 1351843) (lf 1351843)) (node (lf 12027664488512300269574) (lf 1116994970222805036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108807751488355205487820840) (lf 882795693293994020) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7379382255801213173892) (lf 3211625) (lf 8560036937906308562980) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 6715425574329711493144) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998050958) (lf 1116992771199598646) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 1004423675128807474) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 1116999920173121560) (lf 7231970447087142141994) (lf 12013756563)) (node (lf 103915996881045) (lf 1134992876326158364) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843353) (lf 1080987069293920352) (lf 1843353) (lf 1843353)) (node (lf 16980598971) (lf 127550597431391) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 1116991674574110772) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026797) (lf 109963377033256) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321697) (lf 122605478772748) (lf 6510321697) (lf 6510321697)) (node (lf 17249050865) (lf 882780301003620360) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 738671709997269012) (lf 2483101701)) (node (lf 1026919682161262724) (lf 1135017066924834832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 117661435084844) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 122606553235492) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3506545) (lf 7305757420083579682852) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 9297978751853001097240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 8265105217603160948794) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028083) (lf 1098983325056270396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537345173) (lf 1134996726765027356) (lf 9002902918560800620594) (lf 10537345173)) (node (lf 135801968418967) (lf 9297969746852769595420) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855819) (lf 8265105228598277226574) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 990866690986311688) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730837) (lf 1135009371618508858) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 131948912050216) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876131) (lf 122609103093772) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 738671705165299724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 9002812830075578630164) (lf 1006706695)) (node (lf 1035927981061849222) (lf 702645109048705048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 8265105211006091182126) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788193594314408036) (lf 945860936248999974) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3359103) (lf 8560199067492894195748) (lf 9731956875)) (node (lf 102816619585683) (lf 1117002668952191000) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810629) (lf 138552156323904) (lf 1810629) (lf 1810629)) (node (lf 2023543) (lf 1099000917779185732) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 136352529055784) (lf 8560280145480326545468) (lf 12282175639)) (node (lf 8120623129) (lf 927851484870721564) (lf 8120623129) (lf 8120623129)) (node (lf 1567320846489067548) (lf 122609640030271) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056863) (lf 6567779555349635563528) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 136353133650040) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 138552156323880) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1004392886789505044) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 90167201529868) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3293533) (lf 9002920916466635718676) (lf 1122313)) (node (lf 129205167055019) (lf 981868287690604568) (lf 129205167055019) (lf 129205167055019)) (node (lf 120960038027460) (lf 963882482523619380) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 1004423674591936554) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 1116982327450206224) (lf 9002776811174164250662) (lf 9731956873)) (node (lf 4094074917) (lf 8265123213309972791320) (lf 4094074917) (lf 4094074917)) (node (lf 12618104422856248573974) (lf 131955087179888) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393833) (lf 122609103372362) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805780629) (lf 136347495268387) (lf 990902975944425546) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 102258474057768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 882780300131205128) (lf 16980353229) (lf 16980353229)) (node (lf 2023615) (lf 7453250292487068925960) (lf 2023615) (lf 2023615))) (node (node (lf 4362346521) (lf 1135043458626453624) (lf 4362346521) (lf 4362346521)) (node (lf 178125514752004) (lf 837768490630152236) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449927751) (lf 81371108990996) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 1098976173398310924) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1044956066809085964) (lf 1138823)) (node (lf 1351717) (lf 9150395787665754980368) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 123151745286188) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860028456) (lf 909817291058266148) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 900803498022609028) (lf 3391851) (lf 7231889378995314442276) (lf 900803498022609028)) (node (lf 25841409253391) (lf 8043591147639215128600) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510206993) (lf 1117004869988712502) (lf 6510206993) (lf 6510206993)) (node (lf 7718199347) (lf 1099000916571226162) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 878300893853155356) (lf 8560172049193664806954) (lf 1220629)) (node (lf 846776247694688404) (lf 85766202294300) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16711950489) (lf 981897982155374670) (lf 16711950489) (lf 16711950489)) (node (lf 16846250171) (lf 134153237332076) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944730714125) (lf 100066497396790) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 1080963973643681832) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 105014500835340) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 8117477194329896861704) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 8560036929110215540756) (lf 4630618117)) (node (lf 30239321546759) (lf 1080976070419546128) (lf 30239321546759) (lf 30239321546759)) (node (lf 15638012101) (lf 136353133035564) (lf 15638012101) (lf 15638012101)) (node (lf 7315742763) (lf 860280998456541222) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 3277173) (lf 9002857874867945439268) (lf 24740957921293)) (node (lf 16107552912) (lf 109961363849240) (lf 16107552912) (lf 16107552912)) (node (lf 16309248211) (lf 13691846720) (lf 16309248211) (lf 16309248211)) (node (lf 16443662517) (lf 1004413780731969604) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537312389) (lf 4496654376) (lf 1098976173398786098) (lf 10537312389)) (node (lf 1107989974220161174) (lf 900822190524940316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 8265123247394833252438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 6051198663690790535176) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282853224602) (lf 138549404860480) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100906021045) (lf 113263120072744) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892515) (lf 120959097602060) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 990873288056143884) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 7748479269057321205780) (lf 4764917767)) (node (lf 2751782921) (lf 8264843990133075312664) (lf 2751782921) (lf 2751782921)) (node (lf 129207314800843) (lf 9150422829054728552500) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358828) (lf 1044940128051331110) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745222795) (lf 3506559) (lf 945846088949710884) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 981896879154085912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1613973) (lf 981902372551442496) (lf 1613973) (lf 1613973)) (node (lf 7986798679) (lf 990900776048754758) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159239) (lf 100066497314860) (lf 9003056046445689634876) (lf 12282159239)) (node (lf 3557105689) (lf 1117002669220626460) (lf 3557105689) (lf 3557105689)) (node (lf 123709890977949) (lf 74773166129160) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 7453223270889304653832) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 1080977167783411747) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 1008923970718318632) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1004400583371014164) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 882796790993436684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9002956945263654748180) (lf 9739988966106397196292)) (node (lf 1053937981793255562) (lf 1134990677302902808) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 9150512901047276126260) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 93465736896554) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 89620398571544) (lf 7748479278952925855782) (lf 3422724115)) (node (lf 7852171301) (lf 9298167903037351002136) (lf 7852171301) (lf 7852171301)) (node (lf 9076798001593970114710) (lf 981897981886939214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 1044950569250971730) (lf 17249018101) (lf 17249018101))) (node (node (lf 1269787) (lf 138549404860460) (lf 990907373990936658) (lf 1269787)) (node (lf 103916399583387) (lf 113254932512808) (lf 103916399583387) (lf 103916399583387)) (node (lf 9298167940976811278492) (lf 945830694914506760) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105473) (lf 6936777487219280986120) (lf 2105473) (lf 2105473))) (node (node (lf 6510092321) (lf 918817896531165200) (lf 6510092321) (lf 6510092321)) (node (lf 13758963909) (lf 1116991671687872556) (lf 13758963909) (lf 13758963909)) (node (lf 16577798375) (lf 1099000914557960212) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 990895278289027084) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 1044942872669356044) (lf 548869)) (node (lf 15100813465) (lf 918820095554453520) (lf 15100813465) (lf 15100813465)) (node (lf 15369543813) (lf 927841584031383596) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 1004396186398179364) (lf 16577781959) (lf 16577781959))) (node (node (lf 84122371432583) (lf 3539297) (lf 1098959680724369428) (lf 84122371432583)) (node (lf 59926403964965) (lf 927825091356885016) (lf 59926403964965) (lf 59926403964965)) (node (lf 43435743043599) (lf 9298276004821570879540) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194665) (lf 1004406082942500914) (lf 7584194665) (lf 7584194665))) (node (node (lf 82814444134824463330082835) (lf 89620398735384) (lf 891803992932794406) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 837755296490520604) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255881) (lf 981902379933450326) (lf 15101255881) (lf 15101255881)) (node (lf 8389615707) (lf 1099000918718709842) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 112161864310830) (lf 1098999263142969436) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 109962840096808) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 1044957718224109576) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 7305757404690416893960) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3506497) (lf 134148204101644) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 112163608985616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093634) (lf 113263120072748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803273) (lf 990896932388569124) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5033287691) (lf 3342701) (lf 765702103854563364) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 900819991233216536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184725470298128) (lf 927843783054721082) (lf 184725470298128) (lf 184725470298128)) (node (lf 16846315699) (lf 990896933999181884) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836931263069331460) (lf 89620667170844) (lf 990885383758381098) (lf 10182836931263069331460)) (node (lf 1098981675319459988) (lf 1116978477548273692) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 67626206978123) (lf 1008923977966157910) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019261) (lf 747672307484426248) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237020685) (lf 1116992774085738550) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 1116994970222805032) (lf 35738221977645) (lf 35738221977645)) (node (lf 942187) (lf 122607492284428) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 9002956938666584981512) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 8117333085738890510356) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 8265105194513416765456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1117015860944044076) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1004406082137194534) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997286160605188) (lf 3187075) (lf 9002893903664964468772) (lf 9887652997286160605188)) (node (lf 32439150206995) (lf 1080947480969347096) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007251) (lf 138551887888448) (lf 2007251) (lf 2007251)) (node (lf 136905641205941) (lf 1044942872669577284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691192343) (lf 13423108136) (lf 891816087560699964) (lf 3691192343)) (node (lf 3691421721) (lf 109961632284700) (lf 3691421721) (lf 3691421721)) (node (lf 53332555816989) (lf 9150593986731289870426) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 7453151213295266594824) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778255) (lf 136352865214584) (lf 778255) (lf 778255)) (node (lf 1135011022429913244) (lf 136352864600104) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990819) (lf 12818677772) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 765702099425329164) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 8117450179329202356244) (lf 11208302727)) (node (lf 57727112224777) (lf 819738698689347608) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058123378647646346) (lf 1135006070465888308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 1099000915765919782) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 89619861864464) (lf 9003056033251550101540) (lf 1187857)) (node (lf 3557187621) (lf 7896134288639582126104) (lf 3557187621) (lf 3557187621)) (node (lf 16443285653) (lf 1117024657037197376) (lf 16443285653) (lf 16443285653)) (node (lf 16577880279) (lf 1098987168514957382) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619751945) (lf 13691543596) (lf 1044942872938086468) (lf 18143619751945)) (node (lf 8120705049) (lf 1135019266753396764) (lf 8120705049) (lf 8120705049)) (node (lf 121510733389981) (lf 738665109907603464) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105535) (lf 9002749773083725561864) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 1080987063388209192) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1004411578487455764) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 846770192460890124) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286739) (lf 3162419) (lf 108858899480588) (lf 286739)) (node (lf 319523) (lf 112159850037264) (lf 319523) (lf 319523)) (node (lf 47834057990151) (lf 109963645501484) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 846766896274964516) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499205) (lf 3309923) (lf 7305658340891777351716) (lf 110510650499205)) (node (lf 33538124849165) (lf 1116976278525018136) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 927841584031465526) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541480) (lf 1004411580500721714) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161191059) (lf 981891931351760920) (lf 7231925411090868355114) (lf 14161191059)) (node (lf 99517816152213) (lf 1008892084880736284) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711868569) (lf 1080983770759037018) (lf 16711868569) (lf 16711868569)) (node (lf 16980599027) (lf 122610311331932) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 98966985769012) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 112162266054696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1098953083654496264) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 8560136001704948105224) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3195205) (lf 7748371182666264117268) (lf 1089541)) (node (lf 98967120789636) (lf 1008916277358231568) (lf 98967120789636) (lf 98967120789636)) (node (lf 8486466157489704943750) (lf 136352864600108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 1044957720103157796) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624270987) (lf 3408241) (lf 8560090981101837107236) (lf 13624270987)) (node (lf 11745419407) (lf 8264961083723387158552) (lf 11745419407) (lf 11745419407)) (node (lf 50033618214931) (lf 112163609329722) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 105015977803836) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312403) (lf 981891931620196380) (lf 9002857882564526833714) (lf 10537312403)) (node (lf 30239992635415) (lf 8043591149838238384156) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 1080987069562355808) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 891787497707765768) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 981886984287633466) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 117653516058664) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 122608700391436) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 1044909887589253128) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 6936777493816350752788) (lf 13221798021)) (node (lf 819750800901554310) (lf 6641530511643681980440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094792527882) (lf 837765192497971246) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 1004411579695415334) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3416479) (lf 8560181053094384680996) (lf 3154239495)) (node (lf 102816619602099) (lf 927851484602286104) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443400389) (lf 123158993305664) (lf 16443400389) (lf 16443400389)) (node (lf 16980549813) (lf 122608700719172) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838921751) (lf 123156241842216) (lf 8117513251714218213436) (lf 5838921751)) (node (lf 8120705079) (lf 1116978477548437532) (lf 8120705079) (lf 8120705079)) (node (lf 1567305453124927516) (lf 122606552866852) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1139548161054572732) (lf 9002677715489687502856) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319055) (lf 123158993854560) (lf 1319055) (lf 1319055)) (node (lf 1564735) (lf 123158993305640) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 134148203995148) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 909817289648668684) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 8560181044298291658772) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 112160386908184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027460) (lf 1080973873812209716) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194347) (lf 1004410480452206634) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957193) (lf 927831143100301328) (lf 7305676356389798494246) (lf 1140957193)) (node (lf 29140480991253) (lf 8265105198911463276568) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 117661436018774) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 1044946171204460618) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 119859854393388) (lf 990900776921169990) (lf 10268893333)) (node (lf 32439015923739) (lf 9298275991627431346204) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218701) (lf 1004393985495842824) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056383) (lf 747672312182259720) (lf 2056383) (lf 2056383))) (node (node (lf 4362346525) (lf 1117015865977405536) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 1135039055815114792) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1004423673115541524) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 93465736462348) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1098989367538040844) (lf 1204357)) (node (lf 1368227) (lf 112159850070032) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 1135009369000722476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 1004410480049553444) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 900799099506311300) (lf 3260777) (lf 747687705345048612) (lf 900799099506311300)) (node (lf 11068532865973856059428) (lf 810731500105793560) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1071978770998018190) (lf 1135007169977516086) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 1044957721042681906) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 1135014318682636312) (lf 8560136020396645777450) (lf 14161240211)) (node (lf 134702859460773) (lf 810733698323677212) (lf 134702859460773) (lf 134702859460773)) (node (lf 2040009) (lf 1117015866312949856) (lf 2040009) (lf 2040009)) (node (lf 16846315739) (lf 127558314983528) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 1116999922052169780) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 112162400288808) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 105014366601228) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 7453376393276635529224) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 9002749779680795328532) (lf 4630585349)) (node (lf 1026919682161262724) (lf 927853683088670736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012103) (lf 119860458373164) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 1098983323445657636) (lf 7449976939) (lf 7449976939))) (node (node (lf 909820593553129611) (lf 3539313) (lf 7453331372673524531236) (lf 909820593553129611)) (node (lf 16174669969) (lf 837753097870065688) (lf 16174669969) (lf 16174669969)) (node (lf 12470512451469747699730) (lf 9298140900131284402234) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 891820484734795844) (lf 16712114419) (lf 16712114419))) (node (node (lf 99516071190661) (lf 1135014318951071772) (lf 9002920932959310135346) (lf 99516071190661)) (node (lf 135801968320663) (lf 819740898383806492) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 8855401038958056620110) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419804) (lf 1044909887320064008) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 846764701413228692) (lf 13691805760) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723570810909) (lf 136347495432232) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 115461539381260) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 747678904554258444) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 7231970434992514236436) (lf 2617319431)) (node (lf 2751782949) (lf 900805697581842456) (lf 2751782949) (lf 2751782949)) (node (lf 113813212455051) (lf 819754092523339828) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429734148749317144620) (lf 1004418176765280294) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956871) (lf 3383707) (lf 909817291930681380) (lf 9731956871)) (node (lf 133603213631667) (lf 1135017067461705752) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007261) (lf 963883575726948416) (lf 2007261) (lf 2007261)) (node (lf 8121147495) (lf 1004413780866187334) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429659287) (lf 95668450738220) (lf 990895279363031100) (lf 14429659287)) (node (lf 4362510377) (lf 981894680399265820) (lf 4362510377) (lf 4362510377)) (node (lf 15101305051) (lf 122610311200831) (lf 15101305051) (lf 15101305051)) (node (lf 1007735) (lf 6936714436824497684488) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 138552156323875) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 1008919572671741992) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 860278798225293332) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 1098968476816801804) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3342685) (lf 8117513229723985657876) (lf 13745036271623)) (node (lf 129204361715851) (lf 1008889885857480728) (lf 129204361715851) (lf 129204361715851)) (node (lf 14765629636) (lf 1008918478797406260) (lf 14765629636) (lf 14765629636)) (node (lf 16040943823) (lf 1044928579018416170) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 878287699444989976) (lf 6936777503711955402790) (lf 10805715081)) (node (lf 4094074901) (lf 9150566928849641881624) (lf 4094074901) (lf 4094074901)) (node (lf 14430134471) (lf 136353133691000) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 1099000918181838922) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876937) (lf 136350381572140) (lf 9003002010946742485066) (lf 10268876937)) (node (lf 103916399648939) (lf 4295327784) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832738461) (lf 1004410478170505224) (lf 14832738461) (lf 14832738461)) (node (lf 1958111) (lf 8117333079141820743688) (lf 1958111) (lf 1958111))) (node (node (lf 6509830169) (lf 684626310882066448) (lf 6509830169) (lf 6509830169)) (node (lf 1459221259480481796) (lf 98960341893164) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798663) (lf 122605479493652) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 882808885621522444) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 120953527566348) (lf 1204359)) (node (lf 29140078370853) (lf 109960826978320) (lf 29140078370853) (lf 29140078370853)) (node (lf 113812943986823) (lf 131948912050220) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803303) (lf 1004413778584485924) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1138699) (lf 3178861) (lf 7305676355290286866468) (lf 1138699)) (node (lf 61026049810471) (lf 8264952076524132401176) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948817) (lf 8043744286519220420662) (lf 7583948817) (lf 7583948817)) (node (lf 16577896691) (lf 882808887433527356) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182728842672787832836) (lf 819744752848519196) (lf 882798992701292586) (lf 10182728842672787832836)) (node (lf 1098981675319574692) (lf 109961632120860) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1117015867253129368) (lf 1008919579919646798) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846119099) (lf 134148204101727) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069845) (lf 109963377926198) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860085) (lf 1116992771199516712) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 122606686879756) (lf 876645) (lf 876645)) (node (lf 1157563659344281824) (lf 909801898767892488) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 747678909252026388) (lf 2483200005)) (node (lf 56628540153895) (lf 1117004867438575632) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495625) (lf 138552156323884) (lf 13490495625) (lf 13490495625)) (node (lf 7449960523) (lf 1004396186532397094) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 7305793448880598712356) (lf 9887580933094851559428)) (node (lf 16107552912) (lf 112160387104792) (lf 16107552912) (lf 16107552912)) (node (lf 14698569875) (lf 113263120072768) (lf 14698569875) (lf 14698569875)) (node (lf 139104933028069) (lf 945863680263340100) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147990677) (lf 100066497314856) (lf 7453367414664683094076) (lf 12147990677)) (node (lf 1107989974220062870) (lf 918836589034422300) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029609626) (lf 9150566962934502342742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 6272559592575707807752) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282651873428) (lf 13691846819) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100906021021) (lf 117661166649384) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 122610311200780) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 1044916484389896204) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 8117414150532183326740) (lf 4765048839)) (node (lf 7046766631) (lf 9150287705672744402968) (lf 7046766631) (lf 7046766631)) (node (lf 120410416439435) (lf 9297996781644673400884) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 105014501408806) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3539327) (lf 8560280132286187012132) (lf 13892706443)) (node (lf 8929061900174174208146) (lf 1008918476918358040) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2007189) (lf 1008923970718318656) (lf 2007189) (lf 2007189)) (node (lf 7986798647) (lf 1004423676470984774) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 102265520603180) (lf 1098981670956924988) (lf 14429642887)) (node (lf 8120606761) (lf 1135017067730141212) (lf 8120606761) (lf 8120606761)) (node (lf 14832853197) (lf 122604673400840) (lf 14832853197) (lf 14832853197)) (node (lf 2105595) (lf 7748371176069194350600) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 1080977171206242382) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601568) (lf 1117010363385823272) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 846758098034458644) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 891803990382395404) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 990873289130475540) (lf 9740061023700435124228)) (node (lf 1053944578863022218) (lf 810731499300421656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302214671) (lf 8265123228703135580212) (lf 5302214671) (lf 5302214671)) (node (lf 16040714415) (lf 122606955888682) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 107212584615960) (lf 8560136018197622521894) (lf 5570207763)) (node (lf 7852171285) (lf 9150666008041444212760) (lf 7852171285) (lf 7852171285)) (node (lf 1843415) (lf 1008919579651211342) (lf 1843415) (lf 1843415)) (node (lf 16712114409) (lf 1044957723190165586) (lf 16712114409) (lf 16712114409))) (node (node (lf 3959660571) (lf 810743601377476654) (lf 1044950569519480914) (lf 3959660571)) (node (lf 138001394393259) (lf 123151745122344) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 1004418174752014344) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 7453286321284087955464) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805813401) (lf 8264825971336519286800) (lf 10805813401) (lf 10805813401)) (node (lf 15369576645) (lf 1135006070465789996) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 860278799299035172) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 1044938474622779404) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p30333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfea954c0ff07f1219e4428866a54f1ac41fd92a5906a22fa951c0fd07f14a8615580ad04f94a7e3eb88be85671dec15981e6a53b01cc305842e81c3038406e802ca53716ec0118252a53316043c88596954f4a645538a6d069a2e52553c363154d4a6655e8c8b06a22ea294bc2150c0246b40098254a52b07bc1cb817f03594a4e0ca80d503cd485e0fe9216a5230244947c20502f54a3638a8388a517180431752898ce219bc2e4528787b6055419c494392864a1c535834f14cd4a1e1b383551725250e1b4835306ca2a9247dd28711f60d9c4a1528786d20d944844f23a50e4a240d481ab1e454a267a581a51e6918ae300862aa50f3d0c79581a71f1949ee0338045012549de154827aa48f17a49234b9f8596203c41643f987c20104091924907f12ace5cf8ab2a42349dc5a78b43072a2c9a4aac795242249ec2e4491592aa26ec1b18914a42f16043c88597242e4672942c3ed0c9e172293bd27718420e5c60a438b87b20e2a941c1cb03aa05ea64ac04700ce024a400c81d10012e7e64a8363069a2e7a64acbb706a23252940c1d303c205ea559cab314f60d2c564527f803e024a93ec06704a949ee30486050ef50b2e10982caa4f307fc0bd527787420eb465552758e2a0e2a908c79524212a9e553834b157949ce44c87bd90f21ef2938c04502ee0262937c33f02aa057404c526d87d610dc2ff842aa023404423d9016a4d7085c3008250a4d3032c153438d87b20e32933c3d90e2a0e32932c18b0379498e32780b504fd08de10a85e7062208da930c5d10c3119f633e86790b91497e10880a304e11e8e14687a2a4bb17441fc525b8c7a0844051923d04e246668dd87c098b3466492d925d18ae0d9c62c525d869a0d54632525ba3322a8454a834f152d49660258142a4af1e0439d43f7807a0fda92ac211015609c23d1c5d70c7a0f8410880a3007a1e8a41ac879106908d62f4804f0469494e2f386d2a4a303fc01f8307239e493e8e381228faf21e43eb524d8d1a1a2c3bd485f8bba083442f88591156231c3f988b90452492e1b486b0a49320dc3ecc81d0fb1491e0278232a48b16dc2dc8720a48716bc2d88720a347182c8d152418a8e29d2457c8cd119e22ba1efc78307a207f41d783dea463085418d9230a47f0f841fbc5d707ed47fe2ea803523fd48f605191f0a4771754398865aa473176431e82110146479c13791bb0fd948de38787930ef548d61f5858f0b1a10ba919c2b5015e0394232480f918e203a918c04b046948be102922d81b603e2846c26304ba4232863d0c70bba17648b550c7a18a1754863522b82321302914c03707ee01f4913c7b7105d489601b83f6a4470fac03680e5085d48860c6818908c5487e250849b146d487640f880991ae20223eec1d103c603e2388c8cf0fb91c3e388870f0b91094e10b8252a347085c8d1521b8c96119423080270e2e172290cc1810a5912562c780e50929485e4138883910a220a90ac70d030a0dca909c3d90e3a4846337877aa41f162c1ec871f0ef507060268408837f06fc0e581c0a3d716ac8f5865aa41b0bcc905c0fd024948261b183511919481e2e98228a40b0964901c22700fe48063f787b791921eda8ffc20d23fb0c0c148822aa3f71c543bd51f98f2a1d1a8fbc8a30fe147d61338226a3e71cbc32d51f1806247be07780c0a3db20e441643f387c20fca8f5c89f118e22228f4c72f0d65479e106803b052608aa8f2c63b0cad0fee1f083faa3c718f41468656a3c30fdc8efc65b23bb20c4451c8c31145476e34182bca3b316d42d7827ca3af0c0c3fdc7310d6505ce0b987fa8f531ea445e86b28f4709c43fd87a3105a0fea8eac6ef02c20cf2420c84102e7231c416416d82e605b40f351d38bb601041fd51d181fe04928e7c5dd060e08aa8e6c1f10392165c3f088d710f5472e1f3869501fe12e28e4c125238f1fcc3eac8ab0fa946c6221809a8f5b1794118409d842a08647a9409b813a004c04d465d8df61c043bd465987da1eb22cfc65d0b3e196245dc63b0cb51eb632780b508c91e962e787b70f7a1e943d688bb11321ac42d18618a1470c5c18490548217168430b4109821604240f344958cfe12523a8c28b21451d3e3a7875f0ea1465e10d8313232d001e0038003236147162c78494907f21e441f51c385520af28e0c8c7108146fe18d91bd8bce46a241cc7a3107146ee46387faa37320ec42151b782ae079a8dac7a910bd46ce00380010be2105a44ac7a5112920ee3d2883aa36318ec22751af908a230c42e51ad8bca08ca8d5c65b1082231c44f422f842a08ba424c7ad109108ce10a82328ff3231c3fc481190221ff646187fca353085411b51a78bca17a4803415f82b6057c01651a582ba0564016415382a6054401651a380e609528d0c58b08a612528cfc81711ae232a8cec3d107bd466e05e80f286930d241ad834306ae2e7a1a4c349192a0d145db434986920d7c5c95199a332466c1b083491549466e8cc8c95068e2b228ccc35b06860d645595197821a1a8c16e5195831206342335191839e075c0de4227841a089a172c2e5232242f4173912e85cb0be417282f52165464e3b3875f03160e2a8c8c2eb05fa42aa8c7ccf30942289a8c6c35906b624521fac3e107e9462e8c5918d006200d47da518da3163cf401d8f22a31700cc01c803f1e49) (ReplayFast.packedGroup 6 0x1e5c2b792c4a59b1fdc41b51e183ba05ea625d1a5067d2a8638f85408dbf1b840a784f48d3f1c240bf83d30a961e0c0f8858110f621f440b8711113a0dd41b981ad035e1cf439d91e1014618f434b80fd0cae227c8dd880f0fd209bc16586df0cd222222b8c155067911661c885711542320c9808c7908b20efc63281fd259e207c404857b0f2a265c4ca869f17fa317415b8201189611dc13692fb01f210fc63852cb830a1c341ba469f943a0ae424e867518e231f434786250c421c3c34f874688b32ccc980857118f21e545508c83132e26541e187152596150c2a3930719024b3422c8c70a60f150c982c6bb0e8d4b2e55092cb19054c0e0c2852ca60331e41e68c7125ff15dc95f52fd87fa11c297dc0c901b60a943358c7ca5f3055419f52f78c024bc297acc8107fa4bce229846ca5e3019c12952c38f3a4b0a977c6750d1d4bb6300825297231e148ce4aa18ae21e745c892ed18f215bc2cd820715423192976c5710f3a0f3410192eb8ada166a3cfc18d0a7d15c692e8c790ae21e7c3a292bf18e14ba6305842ca5cf075c07c52e5903a234a2b8c57118f231c4971c575257d4b868f391f70cb515c663c83cd0ae2320c6328c851722128424d8c71143a31f4100922d01222a861b18aa0a5bf115c05b52dd88a612522b8c2030ae2166a96dc20925b315a42cd52d788a64b560cb871f0a7d47a68f488d2a5a707bc968c78f23394afe1fe84768d3f0f742c784950ef6115434f85c88ae715cc95f52cf8f22467222cd28907fa11b434784590c421722966c6cb0e8d4b2e1c892b8a593178431748b7905222da963c7a110594b16104859aa58708242b5859aa4a3011c92852c183fe04d40dc52bf8406166a95ed21719054aee91c8096a573485c63252b78cd60a9a95ac60124f94ace8da8832a5271a0c16152779902111c459526f8b2e1cf4934c89d10f949762888c70a4b720d43f2480190021f9a928c5e5235148f60c68c80a473018c03281e6a4671eac3f252298392222a912c673092d486e00e8092a433176c953520d8ce61a3a903c047045d48163c191f38a96165a8f4c8830b2d478639d85d50e79255610b895485670f7415951cd8b0247328ebc3e123c1473e1ed926e90bf0bf442f519b87c248a2851c3ed24652ace01a9204922b17548f448fb8bba475a46fc5d523e523760f6919a91b7162c94948d9851a496a46bc03724b9235647d8914919f085c93b48cd87ae49a2464c9431565231e1069250918b0a4c91c48c387c2489245ec28d247922ce2c19218916300fc8e748ab841a481a442c3ed243521e6020920c90db0c5485142a587ae0a92138c21104e109be108826e88270f8c209441987c61062123c20f048d090e1078242848b083c12242a787ae0a9a227c3e5089d0a8e1eb82a2845308341144225841a0892115c20d04550b3610982cc905701041fa44b787ce12da20ac3e30829105e1f1841689670f9c25944b587ce12d2296c5830a591f3641587cc905320ac414480d905620320e4c88503911f7e44287de90972214425481d910a21b23e5c8850f95004640e80108fef20743fb47c9903a1f223dfc81d0f7d205640e88148f5721e43d5487590f221d242ac87910a91f1e43c87c690c321e443047af91661eba454c8b31161201e4598806820f23140834865918a2192322c8cf0c89227646788cc9033233c40c4805919e2012444c8d711111ec646b87b090d3235c434481791ae205a448c8ab117921ce455887290e3230c438485191862142422c8c310891f0e46187c28cdb2324336484f9192213a3f4c8c70fd11e8646387a090b3231c42c475d91b61d72447c8df0eb9223646c875c911723743ae488991aa1d72336c8a90cd9191644e86448b5722342d547eb911616aa3f4c8890b551f9e44885aa8fcb223c2d541c98fd207223f0c7e703911f363f581c88f671f940e447b18fc20722083c7cd020d01863d880608f5f1ecc03040118f5e00423d5c7ab00211e9e3d380108f431e8400852b188ee119a8fec20d0baa47f21b9c3d306e50dd61e9837489e3161427844f38b0a13ca27ac58509e912262c38488889b0f94226445187ca1142225c3e5089512e61f384b88b2f16042cb52a184324a8294cc1fd25314a361ec928ca4fb085c93e528584324a1293ac3d924e949563219254a4430fb4910522b8d5248aa8e9c3e123a5479e2ec91e6a42b0f4c90a47ad842a1eb20e0c3e903810ad61ee82b48463085411844998b1e126213cc21904f109f610c827c84f7086413d440987d2102229cc58b0a7111a61f6846888c70fb4231446187da1182249c58f092512462c78490892f163c24b433b87b60cea19fc3db067d0d061ed8340871f0f641c7438987b20e221c3c3d9070d095610b825484a3085c128427f843209fa16cc21b05b10b7610d82dc89830fbc260424f842e093a216c3eb085913f62c684fc86730f6c19c433d87b60cf2170c21b05c10b6e10d82da85bf086c16f428184320a02217c3eb085d10ae1f5842a884f0fac213442987d610a2232c3ed08c9119e1f68466a34319cc8d045418b16150229ec58b0a7914ee2c5853a8a7f162c29f519587da46522cdc5890b354a761f5929ca4c7086493152318bce48c211ac215046947561ed91d48fb723143ed47e38fc60722957c04107f54ab609292aba492)) (q (ReplayFast.packedGroup 6 0x2fcc18d83151bae00e418b8e630612390417181df03a2491c8d68e49008e176c6b6817b272a05a45354b199b3a2fcc18d83151bae00e418b8e63061239041718b1926fd48466ce8bf306360c546eb80390612390418b8e6305c62c649bf939516ed2c665f983171cc6176c9cc431b9b3a2fcc1ec81d103b20f6c722939f273a0c6c6eb81b7034a2c6458d8b1d069e0e6490886c316514e766ce8e45273e07440ec83db273a375c0db81a516322c741a58b02a73b398c6ce939f17e61d9c3ba804b235a397438186f907b248449ce8133151d4e7e14a8e5ea73b0f6c9cdcc21069a302a9ccd2471c914dfe34b80fd26fe0d3c1a69392a72b1a5c07e93950596204c40787d711724e5e9258122a72b0d441a9939382464a7c35853919c8a398c3b7876707b6397c3a48731192e0d440bb8acaa71f1a8c16d538d814603128dec04b237939461ec83dd0c6a18ec14080b51ca14e2e1b6863d24bd4e263e187f0a70f2cb459583991669471e09191c711554e1601f8123238e08a29c1c4db0e054e060219348a6f713dc21b93738bfe10b29b4d37304514d9644886b097e74da4720936517e54dde11593738d624dae44887f2a6d34dac6ff82e717e70f6c9b4936b1bfe2fcc9b6ce5f052636729b5d33326f6390411a8e4926e64da41ed8e6326d6375c9b6804126ee315c34b937f8596204c40787d71172048c9bec3670d614dee1ec83db26f30b6c16c85b1002e46a29bbd36505e639029b5ce6307b20f6c7fe936b05d639029b9d3771cc617742ed9372a6ef4de49bb8dfea6f3172c11853778bbe136c72453758bb2397a9b9cdff046a39229b8c68f05754db61ec83db01f603f416c8e40a6d34da49b7851b26d94dbe9b7834b06a22a5a9b7ca65069a2e2a9b6d36908b20d3c1a98b8aa6d7398c02591a90bca39749b586f908b14dae3b387750e054da69b28e4126d20b9c6ff5369a6ca39049b482eb1cc54da69b28e4124620ba46eb5367808e46f29b2c3d907b60b6c16c8ffd0b621a8c00b8dd72352398c1838dfe94630f4c3848888945f28c4514ca2919fe127c5174a298942126c5144a319462340424e8d14a59b010c1f992cd044d1a9635386a4a6c71c2439e53618f3a4b129afc20103794d76040920104514d6e02b803701024d6691383f4a6af065c38f853c990f1e0c643535581aa035c01641878312061c9a9c08d010e00b29a8c17f0e120dca9a7c3fd09d14d360a486d909e54d2e24d8a86a693177c1fd5347a34a00b4168833c9a07346c24d8d02a68b126c5ad5343a2aa3ffc0d39060a67f058427e533d8a8a298208bc1170226079a99cc3d90316079a99ac55d0b354cc6071867326614c462bb840508ed4c3e580854515ed4c2e33f80e5092d4b7e0c480df25bd4c0e2508d16a5eb0c3c98c52cf83fa09b41ca870d030a4b3c1ba92e590322082412d21d0549201e0fe92ce90071c34981429984da0e5414c8803100e202441282a50ea6467295ecd1714661274681463387fa15d497946318c6216b431952b9825a04e4016526580ae091a91ec64d04fd4646383873c9ffb043416c4c878b2e49a439d4c8589761da429e4c8387de0fb429d4c81831606ea63ec57703aa4b0263cc45318b931c60a786e1245131960c881e698bb1d7c3b18bfd8a7e2cce0eb91c48fb71f6c3d94a1d8e0e22cc972873c932f1f2441b4995912a20ba22cc45916664af44ca8c5d143a08046328bfd072a265a62ec99518ba4ae46434c5d96664af4642925d266a320a4cbd26518b9265663c8b3304024af422c8997132a31c40df9191037a4bd407c4c7996664af4642925d1906287463c9335190d31e650e8c7d039e31e46324c7d9ffa287263ccb33257a321492e8c8303f64b3c4138883093a31f463c91a11902151494c4ffd990a2ccc95e925d1906127463e867318e211644cb8995037e46440de923d1ffa125c0c3818901de107c01680451f194976101930a990b321499e8a1d24ba31f45998201257a11644cb899518e248b40df81bd25eb01140449326a4bb126c92e52bd98f215dc59952b998ca0ebc5fe5277808a48e40164b33a4ba31e46328b3326224ce464392bd166631940f78459259e209c40e92b9190a1e543a68473261e1c143899276a5734af4599849b18e231f495c854725e94cee2a59216a57b4af499f933aa6830eb4996533f8a863194599931125714af663c8b3318ca321c1d885430ad24af299ec4a124b94cee2b58c82a66b1e5499a525da4ba320a99ccb3318ca4cde0f78b91104e220c2a59298a66b11644cb8995093a31c463e8c790ce61a3c31086250e1e15d43a653338bce08c28ecc22f046200548ec5331883e125a997c1bf0e9e139c23b52eb84061e74975532da33a06bc3ef8826a65715d423b5329a59a0fea16ac24905aa00b2986c17f26194c9e0c3818900594c361d2930ca64b079c19882b4a6471d843b4874ca643196c98fc7c9114d4c7628a809a8dcf1b9c3bd46a58d4a1dea98dc66b05494c6602591a8a62f22543f7523d88b2150c2a2923d03794c56389855b0e994c4e3d087ed04552e461d88b908d3f0e9434f5311875a2ff2987c4590a86151c3a6871319014c363848374a6171e742cd51b78b1a46da984c785260f467439e889d10414c06098812900594bee8d0845301c6037c29d84bf005915ce3cb85728adf) (ReplayFast.packedGroup 6 0x3d12409ccb910c2204a9d5c7710d1d4ea625b800b08314e9e1bb827ea74b0c140d291d0a747174c17d822aa7430c040d291c904554de6183820d0d2a03fc0d391d10f9e1f5442c87f3097222c42908523050a3e7c7bc933f8c9e119a996c5cd271e4c5c11340a181420722994c0a50181493e154827ca46718ec8d5c6870cad3ff61bb82de9b9b029431d844e900318f44008db69b8f17c402c84168ff70c143fd81a5117e1f5c8e84db78c7a0a3492f4db38be649926d5c7d90245369692791e69b431b343a44d978dde4cfa6c9c04304552e7e052863b2356113a16cc03b006a3cb211fcdab1b2e0b645cf8da51b2608fc6e64b9f8bbe010c1128da51b2603f4177832b04ae08a43f6880f05961a742638db6847f0bbc07e85df00860f8411283d907ba1a5c6e39329045608a41438da11b6609e431d809f07f608fc5cf4f1d8bba1a5c11482cb101e1fb211fc20f047a08fc9194ed188720252765c1ef265932e6082869d097132de65b8cb90a8e2d1240ac2cd102a1f9a72fc3af1675305e1d88c169c83148c25c4dbd888605dc04d42d985b2365c1ec83db26f2397c1848dc71c8236f408c8dab1b260b8c6db8da90ff622fc41a91d29cbf37341ec83db0d460c4416d4e4187b20f6c1878ffc9c2705a41fc4dbd9b7a176c6d54dbd85b236f46e685d707b20f6c35182db062238c26e0c43b085936f61628e131c820c4476842d985b2177c2ec8eca928718f432b48ab87f6477432b42d99156364c6d582d9044a010c12b82fb04521fd43f988910fae04641ed8dc11b6e03fc09181651b7a373434a89430d6136f60b283db0dfe232203dc05702d201ea3fdc6950ff522ae6d583db07b23ff41718225008622ac46087f704ae08a2455c3db07b23ff418582e31cbe1a448cb8dcd1b521acc39984d91b790b6611283d907b6096c6d5804305b23ff417188aa9d031be435842d99b2636ac16c8043044a096c455d32911550b666d58043044a17cc12d83d907b60f74171830705b20b6c01286910b7e1a8c1408e812742089c1438f1ca7430f84112820f0fda1fa431e8f1ca73f0a4c11353918c7a237a8fbc52308a120368fb8656844b1de43b3822510194e3e2f8938b8d0e185a9bfc0c50a9222ea9bec07f26eb49cc30b537188f6113a9b7c0a30fea46e63e391f0a36711ec00391b9236536ce6d08dff1b654db62f88616a6bb489c1fd52e185fa08a2908c03707f6489c03f483f907e1f92900c82d07f547fe1348037106e20bc3df889501020d5493051c786aa0d9c6004e89802608ca731c3dd0571397e1ec83db1cbb04341704e59a6de2e2272ac0590101394601f816904c64d72724c043265208a2722c05902d20202720c3d907b63b449c78e889c7b028c0604dff87b20f746ebc64f016a0a026cec86711152fce31e87e8844b2fcc1124d6d802610226a8c0ff0d2a12da644d201010131461b9925497e70f6c1ee926a863700fc17d8169238d08961128dd70636137472447a98fda1fd43f891c10f8e228c22780c1093e195a18dc7a9063637fc5f982e30e5b177c0219329045513862f88412879f01a421642a3814a0312112c72d19121fcc4488bf305c60c6c6ff803f0fea1f5c09183cf044a31447314225844a2fcc17182a326f90f3e18d8dff079e39642ef85dd1c9213847314c898f520c6c6ff803f17e60b8c9ba822a879f0c6c6ff820d18a2398c1e787a911610f3e6288e6305460c6c6ff85dd0e5a00fc5f982e30fea1fcc3eb8891079d314618d8dff007e2fcc17184db1c92177c62887f50f5208aa628c31b1bfe177c01f883507f50f3e09286b30e460f3a627c1a50249223e1d28c0c901b0f749b84225844a1ea618d936d1bfd089618d8dff26ea08921e7c19b07b206a41e48e44844b0c6c6ff8225007e2fcc171822b0fea0f3c73187a90fae2fcc171831b1bfe00fc396812307b61b243678ceb06aa325a3d4c3cf1cc60c6c6ff8bf305c6089401f822b0fea1f5c39681250f52203472281a909ae3962406cbf3061a390434e84c71ca91ea61e78e63063637fc5f982e3044a00fc11587f5106a1f5c3f688590e5a049426b82250e5a0c6c6ff803f1cb215241fd84b91c92133c72a43cf863637fc5f982e3044a00fc11587f311221fd43eb872d07b60a8c1e78c0085471a5c1518e408e5b03fc07e8e55023239021e7cbf305c61ac418d8dff007e0d54091411987b20f6c08c86a905c10cb6220831980921022151c3d907b61a4434a82e102323952112cdd71cbe0c6c6ff8bf3044a0c6473185dd05463674149832c85472fcc18c8e6307b21c8c39783c9036a3962112c2a31c820f641ed810d05c21a4418d8dff17e60c4c73185dd1c8a0b8c72f8731044a1ea43f942259cbe0c6c6ff8e630bba39144478bf305c647fc11293911ad90cb6628831b1bfe2fcc17192e085473914447831b1bfe2fcc1718d5107b20f3c1ed83dd1cbe17646ce803b23ce1fb43f891bb1146314432d938b0cae1c9c3968e3d0d060b04073880d1912313c19682a298a318f47288e3c96334e24060488f863637fc1488e5e901b0c6c6ff8bf305c617648f38e510fea1fc43e388a3018e0e9432d42a38cca0a8c406888e86372fcc1ec87670eea0f7418d83171cc6484458c937f1cba1c0c37c8cab18a209b471e939d84f609e49ccc5af002a08ca9bfcb191b3a))) (q (q (ReplayFast.packedGroup 6 0x17741b78103060e4eec0a682c50b4a068414288b10fda1fd43f991bb10b21f5c44884b923a21acc358819d034e1dfc383873d11a6232c40e881718a214b22d2c3070bba1a542028049005e00548f393b705261fb40d388590972148423384d50f523e720d0c02f06de14ac2ee810327760c1c106869500920f9c2d288b1118e1fb43fa87f310b21f5c44884b9096e474435986b10b0605240d0819d034e1dfc38386d90e7a23444698865103a13d429680a50f56016c0e484d51b0116960a6802f06de14ac2ee810327760c1c06784050092013400a87e70b4a1f5c8e8875d04fe0ddc26a8f228b4b17743fa8811274e3e420a6c02f06de14ac0818405009200542d28293029a1f9e14993788b4b00bc2ee8307041a1a5402488b1118e1fb43fa87f3101e1f5c44891d10d62069c2d2835505951b5e02f82448b4b13547c0410386de14ac2ee80cf0d2a1014024804f009a00bc00a8103274216941498f4c82070dbc29585dd019e1a542028049009a00bc00a810305fa169611587ed10b212e429084671e8e148c2d2436f819e14ac17e86950bba00bc00a804d009203fc0828f41020608ac3f988910bba1acc7a6872f0b49040e14782851e864e9c79f40cf8a560124027804d0c6a040c06780ff1e7a3d1c1b787ed23821a642d2c4d51e95033e29581030d2a1004024804f009a00bc00980cf1e7a3d1c10685dd014a16943f6836f85fa0dba2d2c5b70c6a0f9c42c87e90f4212dc27584111e890dbe8f38f4c819f14ac08185b70c6a1a542008049009e004c0678f5d014a169442e8845275e113a067c52b019e0bcc34a802f0bba0dbc8f38da50fda1fcc4078891080f0b2c1aa86b086df00bc2958405009200549bc814d89aa3eaa067c36f0dae1774183804f0092033c0a685b70c6a1a54200840707ce218c46087e7096e1ac437987fb0be218bc7d747fb8802004c2db84eb085a01247cd436f805e1b5c2ee8307009e0124067814d0c6a1a541f387d90fee474409188b10452069c05d801106de16ac448924a86df16dc1b746dd8552094a1b7c69508020124017801310be12dc2758411085a0dba36bc04f0092033c7b24699814a47da2d2c049009e12e429187fc829b08347b240cf820616fc34a8049009e00bc00b83e70baa1fec067820d0b4a3d747ab88010d31033e2ea86350d2a0f9c067814d0fd1033e067802f0baa1fec08185bf0092013c00b87ed04823d747a98f551eae0ddc16f82e30d333ec43fe4241852622c20a6c0cf005e17543fd81030b6e1a5420284010092013c00983e710b212e425b84eb085a053412087a108223d6c7cb8307276a0dbe26a8f98848302947bf8f891eea0ddc657414d8b0647041e992150e1a061440d881d029a1e840528f5d0a5a0c1c0d393b6829b05342088f5b1f2e0c1c9db8dcd034203440e440cf805e17543fd86350d2a0f9c108828d019e01843f440cf851a084431a87ed1162033a030c0a3042246ec92f806104dd040e31a869508020124027804d005e004c1f3864f06de0b140818f3d1eca3d4c07f85d5051a084405187fb0d32497c13780cf00c21fa2067c04f0092227c430406187ce21643d084b9096e053406782410822485440c806082070dbc162802f009a013c02492570c9e18d434a83e7041a177436e881101fe040c3f687f31ac635847a68f3f23761fa4448829311f6231492f86b30d6219a4384877f0dae1ebe446881906e50dbe024804d06de1b7408280ff1e811b762ee8013005e013402780490802495c34a864f10221fcc44886b10d661dfc3f888a3041a18d41f387ed0fd221642db84b9096e160c2758707085a359c14988df0dba1d7626a8f768dbb1b7410680a3118a1e841eb8669029a033c12084110f5e1d726b3cf791f36028c20887a09023479c11587e1850a3de21b7c013005e013402780490802495c32786350d2a35a479e8d671eca3d4c7aa80ff0baa0a3410880a310220dbc34c826f0fc2228c430c8df0ffb13547b047e181fe1a541f3885d0fa61fac3d384b723a205340678241082206843f046998b6e18d41f387ff0ffa21843d587eb096e13ac208869890230b344088db6a7434e8417882f31e794e867a083071ea9495e17e82ff1e791a662168f5a8a570124027804d1e9e3d9c7d9852b0fda0bec8f3452b809200bc0268f4f01fe013c7b38fb30bb24eec7c9852b1f42101400b80152376216434c82e305de3e0c92b84670a4212e434893bca4af16fc32782df1ef60dac6db4699809200bc0268f4f01fe013c7b38fb30d324eda295c0490a563eca7d8c0a501fe069c29181250f9e470442c84511b1b169c25c452b814a01240268f4f01fe013c7b38401080e00bc14985d9274214ac0628699834e13547d6452b8c76176414980a5041a36346c783e70f821f243e391c1114e1fd46e684510cae196c9d185230a561a0c3c0866324ae3ec431688cb0bda222434c87e48f53029431d87a8a77b0b7c1b5837727794efe2ff842aa77b36dc7bd53bb851e4e823f0c7af0fc14ee61bb9262a76f47248f353b58d2a03fc0d3852323a212e442c87cea76703fc7ae8f61014a069c29184b910c621743e4884510e202fc22693b1893a153a400c5d505c60bcc7aa82df06d60ddc7a9821110014eb69d688dea75f11e423d842b1eb54eb60d388a50fae0bfc8e84f45885a) (ReplayFast.packedGroup 6 0x1cbc35983610d5d02ae0d58ef11e2e18ec3e28ec91ac23c2c5158eff0a462a8c0558f1b0d2a12e4006800508a2210491f40ab94563bfc6b08f0b03563bc429187c51d923c5c5518cb91d2e29146f98313149e02ac7174aa38c7621748da884510661144001923e949f29149188df2815729146f987c51d9235847858a2b1dfe06ac77885231e2e175c31d8043247e20b441891c110b2228c2288cb901563a5c73c86a3021a0b7c1bb8ead0e6a0a4432d4a458f8a3b246b08f0b14563bfc0d58ef11e2e18ec020923f105a470434c8dc4945735847858f170f8a3b242c6858b07de48ac74b84c91be6010407e923f106e1f6408f81a71b8923ee03492348f8b131477f84db1e3606ac7788f17149e1db43b2858b09aa146478587470a461cbc68945558b1a163c034843508510b26077847b148906ae62c8e7903563bfc20882c91be6134426684d31d923c2c78d85db1b8a00f41fd883111463c5c272c28d272110462c6858b0b1e118c23080250b7e1302164cf171b8a00e462c8e79014616342c583ed03563bfc9158e9701fa0a341648ec908d63c2c0d380c50f8a1f5408f42c99b8a00e42c6858b07da06ac77f922b1d2e03f42c783e1059211a401284c10d423c6c1fb82f3080336ac41b42c98bae0f8462c8e790c7a371401c80a30b1a162c1f681ab1dfe48ac74b80fd042223ec2db85bf0982007c1fb87a3246a20b441b8ee10f421f64208812305921fa20d5cdc518b2293c2008df31e2e13942aa8f0b145639e43b6858903b6162c09d813515463ab41c68735035632dc59a839316a12a8e09a813b051a18f49188f1b11be227c8dd8db706d60f2a515c4011be6155455184e48aab100426c8df289cb293c2008df31c5e15547568f1705261db43b2813b026a28ac2728f0b0e9a1cd40d58b2894573ab478b876d0eca3c6c3a483030e622ffa2aaca4f080237cc09a8f170526176462c8e790c7a28ac3e087c90f8e46ec45387f51b6e196c8f3836b0aa931662c5858f16ab02d43278468945700ec2008df31e2e0a4c71e8a2b01de361a515c177149d15561718723078d100678b803901fe04742568b5514563b2426d811f0fa621c426a8f1b0eee1db43b281d303b6163c78581b90e8e1cbc2aa8b67269e1a3c2004a2b807203fc1f38a2b07ed2d560d38f0b16aa135c78d4b55834e3c2c0cd803901fe358c0d38f0b18b22d5426a8ec898b3069c785846b1d920bfc62c4d63949e1ddc3b285890b16163c391857d08d63b2434791d30a32146c41b87d902461ab4681cd031a2d293e5278d6189b2135426184d71be63b2477f8f1b01fe350602091d3106e1f6417f8122890f13bc2768487090a48a2685c49b15c1034606680d10f4131662c6858b0082176c8e9883710661f6444881230d6603ec07f869109823bfa628c72f1e2d2be62c6858b10bd2bd61bb83c2955b151c56e4aa38eda1d9454fd2310e8d2a7694f86b2949f293c3b687650e8e1d943b98a4f0e063c6c78585890b162ab454f930f154615143568a9c95472a8c1af8a7c953f2bf454f86ad15f52ab678585890b160dbc0e981db151304fc0dc4a4f9e1616242c58a89149e2ab4367836f86de314457a854b15f131462a3854915f92ab65448a4f1e16074c0ed8aad027e06ea556c1e10ee6162c1e0830d067a31445568ac3069e1b2457b4c518b12162c6288ac5155e0d3c3648afa98a315145658ab5069e1b249874a4f9e1616240e981db0b162a7c54e8547149e137c0dc4a899e1616242c582e318b2314471782f505f60b9c7568df31d2e1a8c0868dc505be0ddc73c828515162a242a28a9098a33c2c62c8d0b18a20b8c8de4d0b85c616242c5836f1a8238bc2f38dc5034e4c646f94c599e1631646858e2f1a830bec69bc4df1be5342e1718dc5237a37cc0d386c114be0d7c5254c598eda1d943a683bf05c607843b986c10d763164628833d025e0b7a628c1d303b606e25aac58b0b1e118432c84631b8a18d42db8e79003a3c5c91a828d1dc20f8c2eb91df07ed2bc6069931a94bb1db43b28a5b8d9e1d1a524c047046d291e21c87fa9457492408f49158b12163c2c68a2b1a12127467d48fb91f62452412c0d30cd620923dcc7c30f71245648a8a4383ca16340e9858f148e290c69b849d1a16296c5244a4383ca16340e9858f0936128467d8a5b1485291e0f285890b1a074c2c78d351a82127c6848a4714b7024407c49158b1216342c78ae715de23ec24d8af091f71ddc3b2868e91a7043c26048979122225a468c2ef1b4d231e2c6858b01f603fc07e8dbb1b4e1aa426048c1821a4962430cdbb1b4e217e1f7922a90230c1c11448018b1a163c72a935b0ffb36c494e8d9e8ff701a4214473f8f061cfa3f3c71f032e0e323aec7850e0e4c1a39ec63b0d37175c45546438d361c2416645a580e64ba2295c3bd24e910069a28b5486df296c99e8a5c83431e548fd414d932a185a081c1cb25cd033e024804f009a005c00a84ad080210142958695019e040c79e80ff029a0b8c9d083051eae13547b081a703420b7c353836f1eba119c29e919516a50dbe0278049009a3cf426a8695005e111c9d941a19ec212b41bb93571ea6119c7ae85230c8612e48d78698829b013c024804d1e7a00bc0a687d723a2069c3fe414d809e01247b28695117e24543fe4103819e14ac34a802f041a)) (q (ReplayFast.packedGroup 6 0xf84264858d0afe163c05281011aaa3c1c06888d700aa20b441b882f10721fe48e087bf0f922254228844f01da149c13480cd1db64a7472b85f300ae36cc122935b0c32185c36d8665028e1bdc29440cd8be2016424280cd0831040601e869901d321041fd40d180c217442648d7f148e0fec76d882d23824dc2008c4c900223bac31d8f02819b186404086f50dee36749a640558ba201540748269242100462d385a10cda06ac007803d00c217442c6858f07f620b442c89971dee05ac6bd80110972002c0668e53253a0342076c03d034603b405f40d183ca074c077846f01f2111451340cd905a1fe413091ff1b6500466a9803d0ba20fec4178895105a1fe441c85a10b1a15fc2c7870b0a4a00446e38ed7253a394c02b82611b6609149ad86192422185c36d8665028e1bdc07480ed24510046292870b1aa600f42e883fb105e213c41688370b520f842c4857f019a040427684af00220344051848889db16242c6846f1a4d00462c6858f095e293c0088ed700ae4a7472944898cce354c2c4857f08de33cc28b8d310dea1bdc445888d0392191407886870955040642c85a7020212dc0a4846f19e6146456f40cd8cce1494385803d0ba20fec4198891106e1f2441688591072169c2a286af0dea1bdc445884b019a12242ca84ef1539033606687da82d706ac4cb8ef71aa619b4007803d00c217441fd8833112220b442c88390b52169c2d083e10afe29143858525148e3b5c0b58667153a12bc27684ef01a211bc59185450d5e1bdc44585958b2a0722591c58919e6145c37c8d30953b169c2d093a8949f12bc20787a08fb700f42a38a4e82d7291c76b817700ea354c2c4857f0b1e104c20b84ef00b611bc68f8ad90b2a1f6c0b54a478b1a163c5234a45807a17441fd883310e6224441b87c9105a21642c5858f0972003407d8a4508de3472527c49d017d265e0d5863b132e3c82522c04502ee1be435882e30286066c9d880be932f19b4291858b132e11d46784997835619b4007803d00c217441fd882d0a464704052844d105e22542d089970c26145c2c4858b0936351a4cbc6f900c1003e26480611d7a3b5476085cf0d2a28dc4cb852307ca1a644238849236a1f9400784b8946f16342c785f30be228ae726929d1d71265e31d8ece8a5314a4293922891a7019c04c48bb9cc24a74772486f8b1a163c733929d1dd11a162c6858b11a519b633684c91df519b60d580611e2619b426e8ec50b9e0fec41788950d0a1bcc28b846f0c8216242c7861319da126c679468583560184789866d09ba1a5476285cf07f620bc44a883311221be403086410b9e1ac417186190d0a360c1338e2b0f9b012c11746859dda16242c6858f02ee147c21c846f1dbe11ec691466d807a137476246418b1a163c2f985f1080f396c94e8ede8357137c6f78de9035637da150c5d3007608aa0d5c0a500c216342c585cd0c7619046f584cf0d423794260803d07f6005c4168837106247043e488a308a206ac1508de1052637542f384068c8318ec1f28699238220b41fb84db1bc9101e18b91a886271a8c086831305bd0a86052937e83571cd414a88ba80c301846e28685035637cc918886e835719041508ec91b8a00f403087cd1e16131c77f80ff080e0fec4168837238221643e484b90cda169c73c86990355101e15084071d9121be71782931e2d1f3626b80608d0b018426b86850f9a19040e981db0b1606e459147cd89be0182342c0611a6e371403081a70d091f162ef8d928f67005c93f468589ae3c2a336cdc505423b2401e81a7271a0a3478b464185423b246e2803d00c2131c26b84df1dfe3c2c6f98523034e3bc462c8e791e2e0a349c68997247d101e2eb8f168543136c03041ab98b23bc20cfc05f0bf2105a055c695153a4742030c0611d923c6c0558dc503a6076c2c5843f09aa131426e8f0b1dfe37cc0dc81a7033e3bc42918b56833f13746f984c51dfe1354785803918b239e478b828d0c7a4eb2055c0611d92361c26a8f0b1b8a07940e981db09ba37cc0dc81a701f203bc50383fd1409029e1fe8a3680c33c6c03080411be6132477f86950bb602ac26c8f0b07e620cc44881ab1e2d018678d85db07f620cc44884070d2a1ecc03082ff0d61018678d84070f660474256819f07e213a417f85430b12163405581650de61a542ed83fb105a216407f84b70a3e1b640a48833112220dc3ec91c1101e20bc1f08d590afe474435981eb03021c1c3bf816906aa0d9c6c382cb08723b840538ef10a5a3164437881d1cf23c5c6e287cd11160a8432087310d0a0a3403084830cd9029e2c4858f08f6029c8e68cd8814f029c02d844f0b5200423d9cf1b080e1a542ed83fb106622446f987c50f661aca3e2c7c506c202aa3e2cdf31e36101c34a85db07f620cc44886af0f67314451544079e36176c1fd8833112220b440780ab0b1a162c77f83ef24563a5c20384c91be5101e34b85db05e603f4203419f9e36176c1fd8833112220dc3ec882d101e0f840558d590b1a162c3e28eff07de48ac74b82130d2e130c78584c91be60bcc43c80fd0d6207ac0cf82cb0f66152c35947b38b1216342bf858b0b1e34f469d814f269a034443287b28f8b3c6c2ed83fb105a216434a84b901fe37cc3e28a2b89b23c2a3e2c0ab1e36176c1fd883311221a5478b85db0357) (ReplayFast.packedGroup 6 0xcc0b487a300161e9404040d18be617c42ce85a30eca16242c687730c1e1bd406887db0ffa205443787030df2147c21f92a7146d205639986f501a2136c51b8af90be2291c76d87db01fe17cc2f884d70c822054092884b834e1b6a40ac59d25551ff63998af90be2291c76d86f501a21f6c07f85f30b3a059409187d50fae20cc45f87fd10de136c1fd8a368ffb16742d18e808fb71f6c01f816a8fb7183c3578041248e28da399c5f30be217b40f08773067a1bd406887331c9e1f6c019927d1af11f6e2f985f10dea03443998e4f03c21dcc19e85ed24fa1bd406885f10be61ccc74780fd0e161e8e0b485f10be616742d18e13024628dc3eb84db117e3a0443747338be616742f6858d0b1e4a742138a471c8635bc21880fd02d20fe451b470b8b1a163c6bc929d1add1bd626f860f023a06ac0b585f30be216742d1886f0df2137451b8043254d1b6e2c6858f0ff905ae2c6858f02d51a4e26f84e489e7052434a869309e506ae26c81aa8d5f06ac007869189b23652294cda318b236d2293c2110b9a2fca0d5c76d0eca139454f84e5001e06ac6df8dcb0e5e48c46e841ab89ca003c6df804b03561d943b9804b237e1c0c030858903a6076c2c58dd1037a1be46a58d490a8e2dba276cef50a463c0a272c00f1b290e36082869d10290db60258232801f003c62c806106da173427280d11bb6084431e838d0986135c26a8deb1bfa37941f38528871b13941508dd5001e31646ed836d00c237bc0e981db037218f414680d10b9a0e346fe84c709b637ac6f2803d0a4e1e8c8eb869d06d61c8c39a8ddd1bc20c441e5438d8c7a0a34108838d0e5e37942628deb07ce13b2272c36d0542003c272806118b2381c26c8e2b0d22137470b46918c7a0a3405185cd07c200f41c68e3b099238941fb87a3105a20dc418836b10b21f244518313018a196c705854919711396007836d09b21392277c99524c1139626e80610b9a316427284ef1cea39bc1f084c91ce60fdc41988910d221a54336469198b248c4742466d8e5e1aba333c99507f513be26e8061099213bc33384df1da9199e03084dd099213bc33385cd0a4e1a4426f8f070d3a1e8c74e836b021a0c3c16f466780c217cc2f8864589be21ba293c3e10c7a084429344ef8c7a08442e684ef07c20e343208efb0a531a54293d25b07ed13be31e828d042217347608a3709de3b12272c4dd00c2173462c84c909be13947378ec1146e3b1476a8211051a18f4277c3e70e5e13b634a91ea89cb316427286f91d09139631e828d007a1734276438d87c213948ee83f686db01846fb836d0ba2173c2938ece86db01840078df7054238d42648f0318b239fc294858b0b1e0e3423086350b5e0db4767803d24020f9c10887e90d3a4bd474d436d98b2138c1b6438d801e31641508e351bee0e3401e8ecf08d60db21c6c061001e37dc1508e3509de0fec767846b18b20db67878e7f0eda1d942c481d303b6162c91882351e421d1c18a830f071a3acc0de8e9b06da1ccc65b463f8d2a3a02293c4e71e4113be41988911bee38d42648f0309de149c9188f210b2b1a54358452789be1be479044ef9bee38d417187cc8913136423b42a1801e31641f680610b1a162c2e9803b090a12242778df70a52149c781922b09a23a6c76784d307f63c8441b82f10fee0a82294c58d0b1e17cc2f888ba8a4f162c2c7820d0ba6316424285290a4e18d4230803b0b12099411387f50fde1f1c41a88951c7a0fec30b80e71d9e1a0c1fe8a2e8a533164242803b0ba61fb413282268a4f0f9c8dd87e924be1a7434a836b1d360c4c79044f180ae2aca277c489001e316424280610c7a174c27787f1114646aa276d1ab23ba0fea244c00f18b2376c62c803b090a39fc03084d91cea12242e987770eca1a3c34384f10b3e229c3fb84ec89e316242c585490a963512244c03b0ba6162c2c7848909df00ec2e984ed84ca4e7a244c7f50fe21f1c45180c5013e11a431a91aa890b0a4c1428e7e828704340a1401188f6067a007c00f09b20042122c5f300ae098412244498ba647d220cc5d3044d0b262e883fa83570c5411741a3867e0b720b5c5f30be20406700929d1c35004600780611bd2004426a8de50ba200f41fd882d238211ec6e68df68023004400740cd88e215f2008c0610b1e16346f3929d1bb2291c6b284d51bca004426b8dfc8023173c02b826100620fec41b87bf01de01fa007c0610b1a163c0d5800f1bde37a46fe85cf0022379401e83fb105e225406880cd1bce4a745238dd91aca0984076c6f924c103366fe8def1bca173c01e83fb105a470405281d303b606e4066847b0899033606885cf007a0fec4198891105a20e41f28d4d0b1a15fc2c585230a4e37ac1f7922b1bba084c34b80cd0dea1bdc3f4863f0892222c43380ed09e213cc02e841681db16242c6858f1a6a151c5b440d18b1a163c2f985f11bb24a746f340cd8d2e1abc3978df680ab2d742a38d16802313146f5852303ca074c2c58055019a379c2aa8d6501f20042066c58b0b1e11ec67e405583ca074c2c5858f086210fc6f38d6501f20b22007c4dd001d00460778a2c801f19b40d580610eda1d94264800f07c2174401e801100aa3bac77b869507f620b406687e90e8e11d477a872f13ad03362c6858f0be617c4729929d1dad015601e80610ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x359e01e83fa9ac717349c7426f851a09ba6b0c3ad25a5112601a84489ab309846d942d980860b626aac3a526a1080e1019334972307bc5c843f787c20fda458c20d1161354e02391ac835704740d54d4d81b648926a2cd451a9a26d41cb89349a9b0e641d889229a8b26ac4de83a5124d34ee10d8219078a34de1e6818b071d34762e888c299fb2f2c24e8bce84df028c31e826e99b314bc2334cb98bc21bfc221928a996f17ec2fe877a8dbb180436e432d8bc60cb2632c56318c915762ae925c98cb12ec6284a2d9a1a28b424e8cfc98a3063429e4c4f83aa07340dc4bfb8c8e11a25f9c60308552da603681e696bb080406b81e696472c8c89d830720a52c8e17882ef21092bd62c780db03cd2b962a38596956721c442e46778cee17222cdc55908a631e429fc59b0396073c29f876b23892a7e0f8879126812a763b1876b0e8d293e10288db26a629262c58c64948b080491641ad83e206b251bc34f069a2bea515cef718b23a1247dc6970595235e2c4858b1a1a2d5c2a58d1291770c1c1798e0a90df0ff404c484b8a8a2b92400c0ff1c811eee42c84b68f4b126c61342a18b1a162c35084c0823f136c150811f1d9d1a4e35186d28c8300fc8e48228823f183c34982a1023e136c70b85d302d619049c7889b0fee1bd601f86f48e170a1c6d1469d85264cb208fc4db0c1e1abc32082a1098e05ac76080ff0c8a35dc01981691c8a1eec3ea811f1b5e069c26b8ec48c830a8432084db0c8a09a46bb46418542099426d8e168543183c2e8870b05421904132869d1c22366c0078039034a03fc17b92ac8d3b09a42e8860f0d5e010407f83fb105a20dc40787d90d3a20049b38a4905c63a1c6278da68c830a8438585d10c1e1e9435785e7008203fc32083fb106e1f6431f88019ae620046af47a585421c2c3d285d1008203fc1fd88370fb21fdc37a8e111b36200617b8c4e8543183c34982a110961c2c2e880d1008203fc1fd8837105e1f643fb88950dea1864400886e8c8300dc0b585d126ba3912150c84b0e1605ac2e880d10c1e1abc150804101fe0fec41b882f0fb21efc44a8e450c32357c26b8641034e21be08f83610249212e3ed82650e1617443078d9b001e00e407f83fb106e1f64400811f06ba0492400c4d710011a7607f869d05d20fe41a882ca9003366c0d38e2a8fb7179c18b82308ee70aa41bb92f10b6e09ea385c4c71b76183c007803902d617441fd88370fee1efc3ec877304ca09a4712870b1afd1dce01c8e451afe1bd4712870ba6ce0a8452482e31d4a3a4c0d2920a8deb0bec11446db8a32024a354c5231b1a1a62322c5e70c7d19066c181e1806639120b5c16b0b9e21bc2e884db0db505ae0b5870b0c1e1aa408086af02d207843548101046a07841f486f510de191430786a902021abc320816b0e1600cc17181230fae22fc74046f589b6078636d816b0e16183c35481010d5e19040f086f50ee62004437477389ae1aa408086db07c205ac38588d70b1e16343ed929d106e1f6430786af00661dcc72d473381de02fa0f0c6a90202078418886a9266604020f0c86f0d5204040b5870b0c1e1abc0b487db07d6191436d83e102d61c2c46b88370fb2183c35481010d5e190401983f9023e0b8c182819b03c21ccc2c7858d0fb64a7436d83e102d61c2c46b882d01a2149c57a8e3e8fb71b6c30786a902021abc32087db10de212c17f83f8909705ac385860f0d5204040b486ae90030bcc70947db8db60f840b5870b11ae20dc3ec860f0d520404357803309ae3b7c3b9c1690c82212c08f41018b1a163c08047338b1a163c45d46a98c1e1aa440046db8b1a163c51546a98c8205ac385831b84ce0c6a320c0ff01fa23ec3ed86a90de907862c6858f0e6505ae36d8a470c8205ac75182a11c3628dc3bb87650c1e003c0f08ee50d1e0a4c17d8bfa83c3291c3208e4f02d63a8c1508e1b00ce07843b982e3061a0cf4127829b055239c44628ee485430c5c9b3416b948e05ac2d686db054218fc70d42a182d616e430785d3054128de52389d78d0e3b92150c2a111f6265e01f93ba91f716342c580fb01fe13043ed47a3852648ca320c16b0b7621bc3228a470c8119162c6858b0d2a1a5c3ed922b0de9190630788010c82386c43785cf007e0c1c37c826526d119060b585ad0c7f011c119416b8c1e23ec0b586f515f21f6c31f8e1b0d5e292443782ff0df219049238eb88c831a542e88041254d18fe307863f05f60bf432284e48c7f1b6c47d86411d7205ac37a82650ba62be43ed803b04521fcc44884db0c7e21ba320c16b0dea09942e98af90fb60f9c47d804304521fd441a86db07ee3b920b5c8fb1c9e019c0f08773058a0cf412a40d18c1e17cc2f880d109ca1e8c32240d18be617c4320870b01a20b8c17d816b26ce0bfc4374801801e1b6a37ac58d0b1e1bd2320c5f10be6183c3d1886f0d2617c42f987a310de09a44cb8a37006e16740b484d7098e0fec32087db106e03fc3ec87bf023e069c40049978be217cc4cb87a381a2183c17e82ff0f45265e26d886e902b099c11447fda6d608a23d1c6af02d51cce751929d1c8d1bd6747929d1c8503462f985f10e662be4068870b0dea00cc3ed80ff0f451f6e2c6858f1cae4a7476d46f58dea1e9630786928deb183c3d286f509c91e962f985f110de1be4068870b04d2) (ReplayFast.packedGroup 6 0x4e4412b8f6e96fb2df45c0539184c6097484b519985264662996c28d052a426a794c28d26d93c2e7858f28a33309649964f0b851a0a4c7a94b7d9e162df25e5cbcf09362f2a7b6c8bd233209ba5a6cb4d221a439412c8fae969b2d347b2825b1edd2d361338f6c964b2c945a6538f96220eb45c0538b97662c3c1d68b7ea7134b9c15d833f01b223249bfc20501f12b4e5d48b79075a2c2a567cacf15a54de62818426997f32fc67a4fa9851e0a0c7ec4f6b9ed63d8412d8fa8a6e33f4c12c8fe29e6f3c9c12d8f36a6db3f4c1308fc4a127437c1309092a6d7028c0d380bea6d303fc9b3c5db07f142565378bd306ce2eaa848d0d504c242427b6d09704c243927b1c05700b2423a7a8d0951eda3d8c12f8f509edb099412b8f6ca12b09a412e826321294d762eb85d121c94d6e2e985d90bbe459a9a8c60504a54d3e30282b104a54d3634a86b2a68b4d147c78f5704b63da29a2d34521720984845534584b2099c87f529b86ca32f24aac7790ed61ddc3b8929b12a94d0665e836315994cf65e28bbd09362f0a99ac2b105754cbe997826104ce4222997d0a504b243c2794cf29050e3c92996c2871fb14c8614291288fc33ce43f08f649cc3230c01b8e60a4eb086c93a531b80824862987c5d707f14c1e31e828d01464c840604c0f8bae431a5a6cc0f1699482e3b5876323bf1b3c8ef50538d9a17aa59ecb3d168e30641d08ca299530d9c56f4c1d8ed61d8c9054c0f99520e8460e4b3d967a0eb41cb8c0e967b2c7c1ca8b3c9673414c28f4a5194a22ce2982cfff052642e2953d00122320a1485d4c11872e0eb46084ca587423292528c36714a128de51b92a706ce2aba661c1810a8e06b2609ccc11826330a966c5df259932fe24d8cec8e970f043b587630e95304e24d8cbe968304fc19348a991521a22592cc1316820e5459252f58ec61dc4974c6c30e054b462298492916f1e3c34488b725a1304e1d6839718253bfe1428efea5cf07340ee80f896732ce41a68a5e9e8f3d1c17052ad83ea07bc52f52a7946e3282324c7790eee192414089bb015a079a2b0c5610e8d4a7e24e8cbea4ff017c123527d827e06fa8ebc13f23ad47ce3bf91f2873f0e741cf8b50969715145a552759e8e00b2939c55b0e8d04ce0999278a4030b3c900838aa4c31dac3b1930495a306f426c81b694a329541a78a50959f2b3c5684f478ef21ddc0888f46937702c44dd525f8a8e333292dc39916794966301842ea4af1d2426b874ca407036c249518d806a480a671c1a7000526ee32482809323180c213490996a2151c67149019212463422c8367120124264c889bb06c224221c9c39307520eac5a24cd199a2333c24d8cc8a4a71b2c54e524b8bae4842924c64708c948d6351925299fb33f450752338c9209f2915c50d085d489e05881e6a3d7054c8f5802ca4171d1c18b874ca37b0c241c7414f829e46f2295c2cf0a5648060ea833c9eef1b3c7bb51fb83ae0e3a8fbc309079915b62b69360a39b00742154341828a0d028dec54703024732567c49b159d25962b191bc92c725944b185c8a3eb17ec31651eb825605ea5fac35908b11d2e367874a96372c6c58b839717e92c6e1d483931635057619e833b02ba094a8f4cdb70715477e2ba8746a3bb0d040ea838ea3af15dc0df40c38d9e030a8e4c21704360cea8dfc3090e9119de33d8676876f0edc58e51bd897a31428d7c197079146ae8e3939a91ff23f447f85c8a32b0b4c19e516385a615c2857c0ad04f9428e2bb84769b2f365c28f5053898a13f26cbc4bb1b2d40ce1bb827a9f3b0b3c8ea4f7f82c20d0267ec59119f91cfe0f5877f0a9647a439f4ef18f122fb2591cb231efe3e748734e519de239427d8c06909253e761798307215d2bd61008af48e9715e43a54f99859e14aa7cbc1d506813e0636c84f49eff2c8c8194f7787821d2a063c059018e4db27bac3ff0da217aa7aac6d1080617aa7a3c11503cd3d1607f84b69e83010c01d90089e7f058419f4229808608a279ec03500763ce278ec3bf0e993c6e9c091628daf17e436b4f178aee4b02785c49b16fd3bfe01d8eff1c79000e01d80031dff4e241134ef1843a4e847a782ef1f053ba622180989dc30ddc1914da18ed61d8c6d04edb860e1cb276bc6f30c613b2673380730cfe2fca759d2611d5b26541f94ea3959a32f41b38cf69d2f0ddc1e44e8f8a3e130c27e4e858a8611da740c369158d39fe0378254973b29e45da834d173939e617990289ce3065c1c74e6780e6094a730d2270109394e02b92109ca34e847b340c38ed61d8c06143cb832e06341e544fb80e213ec2164e4f8f6a01fa723c27d1c8b005400e80989c870df413f4e41869e2dda2b5cb7317060d5453140c7a4e601fa061c56b0e8d000e0638003018538fe07f87a09c5f10ec03493be9c23489c4614e01840206da6f9c069085537a693184709bc305341fd4ddb97720ee45844dd9824a00340624dc581fa23ea6dbc0b104f90e361f3838c9b6700ec9db4da5807636926d8c2ff27290b5610d82d49b5715ec9974da78bae475a6d1c5cf1d011e8e2ec87a28d3b00ec34e466d8baa19b203dc25d00f536762e6938a9b270bc478e4d8d8b9a46aa6c3c2fb1ca136061ee90a295cb07c457248158ba620526bdc03b273d35e62e892ae83430f640d04241841a09026b7c0392749)) (q (ReplayFast.packedGroup 6 0x4f3425a85870b0a1604416882f1072213c25193c91e3210dc22193d0896b060c6fd8041096a172c1fd88370fee342478c85e51e3e38e437a825705f6098c73287c51b1e019c36e82871d0534262c08587030637ec02084b50b964f2c1fd462984ca1bd225ac1831bf612d478280410b0e16041fa882d105e20e442784a30d0618a49e48f188c5316142c093d71dce17fc27b86290a2634229ebc5870b0a104c2f6862c9e23029422644b580820fd495984b49b9f373c0c18dfb0b06160426a84c51e223c140d384b5278f2acc2a744b58b06161407f84b483074f1c0c153d599ea33b467993d38f3a48329e8cd8f1dce016420a53cf8b0e16049e853c7a79e38e49e98d8f0b0e16049c0882f109e4f1c25253d3808a4f3c71c85870b024e04416882f1072213c25280e702ee024c2c3858500a601a420a8ee6a7a34e0499284a4a6bb161c2c0935ca79f373c9e78d8f007a161c2c08f1f247e20bc42784a30d0e354c78c53cf8096161c2c093c7094a213c4178d1d235a3c629e6d23f1e3d4f2e417884f09464f263438f1ea78f03bc6e7418389ba3b4a054d1bb015209c40c187a088a318ec2285265806201fa8ffc5f300ae20b48ff87f924c94f165e3809114214f0e0238067012d4f065138cf3093a33b29decdd723894ede1ed86e50ef54cfe05a933e8c1701cc30553b587821d3a9d2c6230c3e1722055c1a70155182e305842aa47b0dfc91e53778b6e16bc317536f8bba4dda9aed381264a128a8cfc60104a90dd68cf8374a65b12ac992c851106106be0f683b9017a06ba990c715071d4c061d7919ca5f7189c34752b781a64ada661c3b119854bd620584f49f0305247c0523588364c2a84ccd5301f139ee281862e9cf339e484c4085850a39ea041c20101f1000604280010105482e60c8365185d062621389910c0e1dea098ccb70c5104a6098812907ba03840f38189260146fe2348472a32b085c15a406d80da10a28b1c1f92339414e41a93809e8f0fb41f4846c98e73d1c63083af18e53d1e1d383b5198d06ee09a81ba9e7f025c0318069092d3b26216806d2389399e03480969b431b043814d7b8d8215e43a74d158ed61d7c347470f8c4218943874d0f8d9e1d3a412c11d2529049e311861f0e1d04864128806823f047c0304005824e00140904aaf86c60d2c5574ce98f1a1e0c6744ca182a6293a03dc03300f532762ef935c99370c4491a48c1861e2302646c6e92329205601a8814991717646bd4c1d8dd2458a4b2c71712c92e563778f3e94b7182c73344878b0e121a46ac28d26dd1d2e1ee93248d9b320c97d42b38cfe19cc15d40c381860aca302d3a50c0a2e54669460586960d9464e42b394b603dc07a88d50ee20acc0bb8087269e4be430285fb1aa61a2c366862c8c0b1dc41598a5b010e4d3c97c808d11aa4bd43028c1d046636841c8920b0a861d2a5cac353191918163b882b314b603dc043934f25f205dc07a88d50d9a181490583188c0b296c07a80f70ee20acc043934f25f205dc97a87790eee05c40f3808d11aa1dac3b186cf0e921d1c30283910a8602cc238874ba74a32f490b8ca08c0b1dac3b18604856723543b587630d9e1d243a383910a860acc34582bb0cfe482c668921719e50ace46a8a5b01ee4bd415946058e920c8c1de8f470b8a49d2295cb950a560d4c1b28c8a8a57326c1a58cc485671dac3bb87630ee2391499088c90a3e14ac79f81610e96181476492f1056613f425d819896b7184468a8d0f0a8e2d6a366c5b10d9a0c9c19183bd1e8d235652d93b7011202443b8843f08864d3c46488d523920cec16991bf20a64ed494482baa12b42549de932d19a54ef61b28369157d4eee0c6935ea76f110c97a53b58ee2232446a91c906760b4c33e532d86c62b8a990c017003e0262953cc1b254d3f267e48293051a42727e4cfe9050e3f2a7e3cc331872126c61d4c1b9f8e3f22608cc1b18222c827f3d0e52642408a7e3c29505160a447e34fc9a65a3f241438fe6a65b0a4c99653b38032008404c53b180d22fca9d7c603091637ca9d6c06726a139262ef8e48a73f3f141449088a11b069c092800d017d2f2e5e58bd094b74234961908d0d164e7c52d867125ce4eb409d928ea75b4bd43b88e8f0a3e3b2479f88c8a73f146484692e70ed61dc43bc8777249a4e7c97a88c8a73f1dac3b887790eee493433a8671232a057419f8955237e3dd257dc36515f544267948b4ca12708249164ca186960d946504f6b9ed6424c1338259221109463028250a72b32441a88ac49927324c1a88ac6972b2ea45e3834f17294e265d48bc706ce29b299ac2cf25194236846939f266a4bd49c453358bf64cbe2f2862ca11b030c9cf876b0ec64eb49d786c30e921d1c1c88543211a0aec33f932ea11b4eb49d792f50bf64e7c31685e30b961c8c0739335272a4e448468f0aa75f4e7c31893351ea14eb63b1876b27121b0c3a385430e920e449cf8ba9242e2f0a9c4d3350ee24e229d4d21717d1296e3b5876314b51e9661687a518554cbe609921718553ca678591991e524cba9d3c28f1fdd4e7e3b89335273d2e5e5378bab069a2e5a846c25d04c642348448fc5006e4c1a9d2cbd317560d3c5cb53a396ee298c9d0c36717054e7e28b9388a73709a412e910ca37f1dac3b18311237d4e5615682baa7234e549c88f64a72b) (ReplayFast.packedGroup 6 0x33c34381830b0e16041df84c51df2342442d884f094512d60c180cf01e623721dfc1830f8a033a182c183019e03cc34385870b020c1475b84b50a9a128a182c0cf0d0e060c2c38581098a154418240f38b9e2052067c183019e173c76683f3105a20e442c84b51a123b8c78084f70eb6130c26640cf819e060c2c185811b920efc0798ef308d63c3426e84c51bea3c040d393c71a110efe0c18847236a0efa2a8c83910b212d46848ed88a9b214441e40e984da3112067c0e9013e060c067854d10c6216c3fb883b096a3b8c21884090382013c6fa87cb1c6515361df8182819f362421f80ce81d3060c2e785830b0a3b346e4803d01d239941fd8ef31e0220b42a688391e1a12d42978ee309ee34922a6c5cf0a8622d41f940e9807a03a40794509808e01a42f68508821b0bfc6d140cf88120c646ae80cf021913460348508821b13146be40b9909e210a04fc09f0306043405c44a58f321a3a209c069086a02621dfcd09098a3c02086c5e90bc6161c2c0810d1c66366434384a3109a214c8e0887301e638741ff83bf08d6153471443bf8b0e16049ea410d821a37242c1858507fe100c1df88591a1236e467784bb19e10efe34385870b020c1642684a2821b172c0da85870b0204343f687f51072215425a84a51dc6039c0778d89048b012421a8e66821b172c01d810c836b161c2c086870526128c42b884f10aa1fdc450889923ce195c2cf85a10d5a184a04fc0b90bd2178c2d785cb03063c547168dc30806027c0da8f0915663bf426883ff1be2069c5a941b58b0616041ff8cf30aae33c204fc03b1e2a0a4c0cd82451e1206d43fa87a90f8e3bbc062809f0ac6119a0dac03b048247f46f881b51d5509160cd803b0526161c2c185810e5e2e7c2a88eef10ee1f243fb938d23fa39dc7559263077e30fa086c26525c102e605c8ecd060a060c6d6841308e204342f58ec70b0e160476686870946213441c84b51d6e215c3e487f90b5e16b42ac8d75117a39b405a827d05360aa41228e4a8ab3011c28ec069087214261e785050131043e07380ef1aea011c284410d8b5e161c2c085e51c2a0a4c0868de304820c1c3fa8855094a128c0738683021e39b43aa88c4821b179470a85b1021a03bc6ba85690b0616042af84431a19043e2c38581021e114c2ac8c40821b00ec14985870b02129442b87c90fee38f48f391fd1cda0b8c178810c882702e476681830b62161c2c08413094a215c3e487f70a3a179470a82930076479c1208e3d23fa0b8c1788de31cda043674f8e8b021a3ff228ec0b91d9a060c2c085870826129442691c108963aec42b87c910b220e418285af1d8e1a1c25a8eb70a3a35d445e8e6d016a33646848ebe8a3b10e46798cf5275e1664347441381723b342c3858101ce03bc6ba84131d8e17ac34380470946213441c84b51d6e142621c8e66882703bc6ba80e70b0a16042098cef19e6142404d441381de110c6ba43058172060c7618c291d8e3b346d6847710ea179470a8ecd05261cbc2e585870b02167c32d86830b42104c18284a48827161c2c2858101ce03bc6ba851d08763adc209854d10e220f228ec63119e6147404d4875914a21d42a64c29817223760c18ec31d9a1f162c385810d0e128c182c85310e6153205cc1830b9602e418283f3105a1f1445a48159b9e205245ac82d105e20e442784b5102a3c0477184f70eb6133620a846d08a6133240ac5870b021a1c251475b8b0616142c0875a8f970c1c40a475b9a0e144469e44cd8b0e16142c08cfb0a2234d220ac5850b0233bc2888d26860b02e40c185cb0b0e1604182803d1cca10541fd4305860a02e220ac82f109e128c34384c31e010c162e585870b0237243438dcf094503ce2c385831e2102e60c180b901e6179418285cb118636246b48043247d0c16417884f0b96161c2c08dfb0946039c94940f38b9636140798f09118620cc439854d1e2903ce2e580371cca130c77e40b98306172c05c80f307e620b4419885910e634242a68efd09863c22079c0b90b96161c2c2830500a601a41f9882d106620e442c8873082a34242a68ed91dba133407943058b960c1441683f2860b21646848e8301e601140bb809281e702e48e0844b0bca3a0c2d785cb0b0e16040798e1d1c46374c8e980411bf620dc419882f0fb21f24439884f09461534714852f1b321d6c3e58e0f034a0a541828dd88f97474c41b87d900821f2c05e828d10f238149dc8e088f97369c087863d1c091d6e34191bb0b5e19440878e0504de1d5614d82bc838f03f419588fa821f160c2c280b504fa11a46149235188503ce741929326b902e674180750b961d6c2c38583038a071c3aa8e39008639949e7938126ba20b441b91c10fb21fdc41c8f011da6043c6fa88b10d1222d43e580f311ba02e4142828f10f2113473e8eb11d324ee4779410f9ab616d42d985870b0615fc022810f005a027c2268ef3016602bc0b680929da7161c2c2805300d210547714e399c723c52741c0e70b9637ea732c3fb2566342271cc5e51c6537ee2c38581094a373e99283f29b1f011c04c4d098d2a160c2c284b29567160c2c286950a9a2acc259454d8b0616042a647c58d2a160c2c2885909651536397854c8897161c2c1863b0895138603f87bf10ad060e0c18dcf1da512d62c3858509c1060e0c18dfb0082))) (q (q (ReplayFast.packedGroup 6 0x49435881a51d520c2474a835511f509c618282e300b638ac18883171d2a3aa410981a5024a1f3c3d084071aa6360a053c05b248e38aa02ec443145d016e0538d8300b61054221805c8297030471e80a51cea3164776405d9b7e0174762803b0946016c20a814b04e20b1c31685e11e260bf439642c780b6105430082571cb509c60738dbf0d063c3c1fb873d106e3bb43e48c591c7a39d20a5c5890b1e041e23b93c080bb029c6c1805b082a0cb423980a71b0636fc01d84a300b6105422080490b1e38bc76f83e3041a16242c5844718b239d478780a30bb218f402e91e7081e1a0c4a1889f114a46ec3e3827101820314073817f122a025c51680530e1a1e842968305058e052c257810710d5103e62c8e751e1e18f42ec8dbf0146029c6c1803b0946016c20a85e30882163c7178edf07c608342c4858d0b1618b451785b70b7217b430080e708d2396c06080251c8a017c3e084c114861e843f484b11df5017605185890b1e1fd43f887c7114603044a180e71451016e6df805b1dda3c3c64587f11146316473a863d0bb2128c2c4858f0cae3bfc24f84a117ad016e25a8ec500b6177426d8f1280b736fc0538d83096a3b142aa8edf00ba136c02d8f1280bb13746f7405b877e128c01d82270fe622443fa87d70fda21648dd80a507c608346ab85890afe163c18283070f56265c9c281250d664dbc02e805b1d5207ac0ce87b10fc621ec40c91f306aa364c74a8d5515f2495477d8e75096e0ddc2078cb2896b36fc01d84a30bbe089c3fa883501530fdc78740a79b7e12d478985dd014e3bb405484a30076089c3fa87c718b239d445e8f0e8153316473a80a3077e1774203803b094608346ab858d0afe163c12c8e5b253a3b7c1f180ef0aae030478787c10c7a4c1c46a88d91eda02a43f487310e521c948f382c70cd217dc3d7453f85363db2053c4b51e2617746df803b094616342c780a50a7e096472d929d1dbe029c27c8ec4814f111c03a8dbf03ca074c2c780ef0b0e03e423d80a68b0f07940e980f908e6289a29fc0a50076128c11387f50f8e47ba25ac4b5080f16342c7805700b2101a25acdbf0b0e3bb462c8e75014614fc76284cf1df60f9c25a45879b7e0f94052853f1d8a12d62ab83050969155e01d84a3041a1e9c3e191ee8a7f00ec25185df09f3230c41b87c923dd12d62738dee894736fc1498f0e891f17743fe934c860b03fc07e8304882b099403043bf8d2e1a54182ce9515f23bea0f1c695097106d62a581f1190d065636286b70b91027e29f809e832317fc21340f3832a064204fc09f01e6161c2c085850a0234d2079c09f0b0e160467f409f896a03cc04f81b509ae31e20dac09f01e61bf420a84b503c61d8c3af87610b0a160469389cf13a2131c2828131021e06d422e84210da217220f1c0f3013e1a8c0f183050f3613fc3b085830b0a34fc2c2858319ba1c5c1a78571193d0c162c081e30b0603cc3b08763013e1a842c28d3d021e106c18241e3813e1a8407987630ebe04c4229809f0d7a078c27f85150cb5078e2c285811a4e027c35b86bd0b0214140dacadf18ee0d8469841318922060c8e2410f8262125a079c59b082a0efc25183bf01e612ec08740f3877e105422980f303ae123c64281e281e7114c1df8415036a1dac0798496836b0efc2bf84bb0a7a07540ec81b50ef613e424b43bf8aae10542c085850b0634f404f8755082a0efa3aac453098e043a2abc4150b0216142c185571a79166e26b809e882b13fc3ad859b08291c5e2c1858519ba0d9c576465b8b0a31d4665835915b516660cb871f071515662ff83ce8a83178434741e383c607742bf877b0a8203ce20d80f28a8313f429a8490897b227c4a14191832200b2246c67323e9060e0eb848d0a8104c60ee84fc821f14e429d876b166503a63d491e6819f065c550409f8a7e160c2c080e90a02343429f80e90a02161c2c08cff013e043c29f80e90b02033c8e2849103ae0fac27b85990a76157c4e740cf813e043c0748501019e060c2c1857f0ec61dac3bc86730a0612ec09885391dde3bf426a8d091d8e2a8c78a40e98b0a160429f85590b0a160429f810f0b0e34d424a8c550b0634f4067809f097a471424880df01c610b42db85ff1a4e157c96a8cb5050203a473b44bd8b0a16044f185871a6a160c69e89e50ed619dc25e85390aaf157c693453f8a2213fc29f85570b0616142b48d248a7f13fc3ad810f0cb6317429f465b89fe161c2c28cfa8b3312448e284f70842075c2a085518e2e1c6c2e445098ce64712087c55109fe1544284810e8aa316042c285510a12349a2acc5190a2e2bbc6a185850b020d9c66f45518a12161466585130a2a34a41b38ada8a1316142c08587096a114c2848d350a2616142c385811a6a335c69c851506ce2b9a284c501096a13fc2c084530b0e33fa25ac75b09fe1d6c251c5010609112e06d8496877f16142c08d26860b160c2c08d0c836b1dc424584fc821f1404079c58119e5033e1df8183019e03cc6d683bf060a060c06780f30d0e161c2c081b51d76112c42191c1109e227c25487a3021e38520dac3bf060a060c06780f30d0e173c2c38581094606d442b88551c2a1f2444c84b51aea22f4736864f016a14242f9924f1c9514266ce82611c9613361548a5a896b173c21c85090df2184a1dfc4d5096a) (ReplayFast.packedGroup 6 0x14b63c992e88933242c4e0401b8a2e006a23ac6e5067d0dd63c18596819b00dc4f2402b83860dd2014cfa9273d008e3c183af253249a48c8401b803603344e889d48037033400d851913a2270200dc0cd0bea00ac01180290036274429643ef8f2e4b121c6c78915c90c0678587e0819b0334180899913ea0e341b0891687db40a482182f120990e361c68301819a0c0448043e986ba0da422c4301819a0c0448683ab075e256a180c90d019a17142d986d30a2a006c8d4802b07da0fbc1f480cf06020b7c1e382e513264cec48e43e98b8a16cc06686d307d20fbc23a8543126204d42744475a42e27bc1ad8992871b14644e440cd819a0e3428c8948871b03341c68519138d0fae1e492a6871b0d94486421387763202066c0cd0426244c2fa89ee842714441f483ed138215a423a40cd89320e341f58213019a24342a5878303e2165c43e871107d20fb41f7836713aa27a4067855f1366209427440cd833616441f483ef0a4216ec08e80cd09d116ee3c1854b03e2165c43e87111986243224cc023003600ac014890b0a590fae109802b004600a41f4801b07de0fac47b813f09d215dc29643eb84260fa41f785f5126604fc274857713a90e3648b85f513e9084e10984d71e8e2762109c6ab0426135c1c6890d0932246c1f683ef0762152c1f583670e0a1c1c29c890e89330fb41f789330762152c1f587050e0e14e44f4438d8d560e342a588f70bea24ca1c6c90d07da0fbc0fe83af2532321c43e87050e0e227429c85c1121d084e10986ab09ae0fa41f688dd071a11b424c438d8b760e3494c890c871b23743c1887d113a0e3448685c1875e0d9c52189e8871b23744878707071a1cea2ddc8dd023a17142d985c10b7623fc4b781f70e0e321c1c881be8427135c10985f711ba190c2a289e90bea243a321d217121917de1c685c50b6617042dd88ff12f617d61b3890c893315144e6438d875e2432109c6ab0b220b8c1f784df04260e44186838d126241dc828810507d61c1c409864287d706d464381f711ed0e361f683ef190614e40ea87690e0a0cf40da892111ee0d5449942138f0616441f583ed07de084c82d90591bbe417482f854b122a23dc641853903ee05f40ea81d70ed21c143b584fd093224b4243892a842716441f483ed154224c4492836b042611b4494421387d641b41f6907307d2419c1f790770f061aac2c081f10772165c43d887d113a084c39b870712dd084e6f682e30e4e18ec2eb872d20620c448288213071a17d42fb888895430fb41f780cf124b24941cc890c924b24941d8890c8aaf0ec42ab4a438e0e1e1439d4a29a5ca3552502c1db0ef508a62ef822893ff1b9419d484188f6359c4208dcc93e7062c1c349eb841a00ec052931293cf00d42ec880d044d161e167833b06721da42c349e59c2202024f1c5f924fd24de3b4874892632454498893693a30fa41f6857508d90c062b188dc85db0c0417640cd87d20fb406649b7a6da099c9b84997a1c60bbc89c493193e6151c4f5492fa1c60bac8564915922a15242a589e6922b24c42a2892e921b26dc485c3e907da11c23a8c90b0ea24382485c2830522449a474c673092123760c68c8291b30b3c1f948d59dc20c9a462c36906ca2b2a45acb6f06d22982457d325094d229619f88a18c0e1bbc1e7487782da06e243ac49b177921ce1cc936290d702346504853816611a2428c6070dc60f3a423c53509d1210e33993b0868f0d641a38b92907b0d845c5483ba6b6327486285cd218520561ee80dd0166079a3fec5d10be637823f1c67324b11f2e06d85088f8b15d41e647af88724c2a3d5c35318ad1e9e45786888f47055473f400b8d2e0bac005479ba55600123adc6ef1efd13be2778d1c8eab1c741c7473d8c9614c42334729816a193c13e472590c612da181c3071b490c061788303060e413a176c2ed05de0c0489742eda0ca0bb482a47178dca4be237ec39725a5108e3398423092d0e7e360874687274e1c1c9839f16751b9e2dc85b10c5d1b462c686e68d431a9417046698d2a03fc9c942af855e094a32dc37905c1166e56f8d0b15b1161e0ea838a8aaf1e140c085491d95053e3c4814e8aab09e4056922681d31764074452d921a242c01644c189822fd457144c186b60d9c54d44b59faa0a0c7f744b18bae17442ed9188895f0d9474044a395fe0d8c67340e980760a4c074441584324652203c3dd0f3a19d43bd43f38dca0cf21dfc2d106710c162f185ff086618ba0dbd327036d0b2e7e4911f218a0a14804404f809e17a420442718bb2203464541f98dfe4b22054c1f503f227fa053c3f3254a368a005c5f30656097c30c88930ff2203c123800b0595016e02d8e2b014e018435780a91b06011c90382e3248e08cc76285e700820b247898833077e22446d1414ba63e4e32054c05b1c56491c6df80ef03a601d40f280f903b6016c71580a7035606e43578033080e0c14030858d0b1e3b141f085d11a3a4844416883704c21f2472d814b253a11144748a0501761e82053c05b1c5617940538ec51b7e00f420a8d8301de02a441b87d90f92052c8d6823100960b8c6f7830504e202ec092441580b6354c71540a9814e3b140548dbe881f012c8d642c78422028c3d0427185c60f8402d8e2b060a09c478985db077e474c41688371066203c3ec88910246)) (q (ReplayFast.packedGroup 6 0xefe2c4840686e305641df43418f2233a2192c3bd2669038600d829b004e0382153c03921190a962af86cc853b19d44aa429983d647ca0f6c23b134d06b623b90948197032c487829881970a6401380cb035a086c10c928d135a09b40f6429992ce032e0658dab035907b610a821918361f7a0a3c0db2389032e0a380cb121e24620a3c21b043206b494680cb1246009c10a8919183609b43ef40cb853a06b406592c311d5032e065821b043206b494688e30e762392065c2a7043608640d6928d042a032c953895e81970d0419282a7053a0a640c08583004e07b4065821b043206b494683d7028e1ec40e482a5103e202c40d895d22c648543a9832b1199051e10d8217028e25743ad896b02920dc20a3c14706e3145447e4341853a0dc40d6821b04324a341a089ae86e30c9414c829d035a0d044b6429983da009c0658215043202f460d8298854b009c06583d70436085c3d881c9103e202c8b187530f160a944ff88a113610d063cb9314864b086c10c81ad251a26ac39d8960854f0a9c1cb83a112c10a9e10d8219035a4a3449989aa853f201c90e82a6853b1aac14e821b043206b4946893312c10a763558971123207c410d8219035a4a344af817f064a202410d8219035a4a344af821521560dc4013821721160a7414f886f12ba25842c0802707ae086c10b8791100e209c40f81c906822222437c8f1004d20263558971043608640d6928d12be0c9410b841510de43dc1b88919004e25844038827103e207440492b712d2036c47587cb088e21cc4b691a112cd21ce2a388b290df095c49d46ab864a243c10a828305120a2c7ea432590e6086c10c81ad251a009c14d821712c225c449d82b9057624cc3c890eb064a21bc11d881f1ee22574404875b15e21aac6a6896890e7086410a8c1b121e1f7e10a8219274e429a39dc21504320e84953402b8e121e14439802b261106b639d87df035a086c10c83af077224bc4f989268fbf06b410d8219137a1cec1ca83ad136a27cc49a473b921e06b22b6c4db1f251056013829b057106b620a81ad004e0a6c48c82b9004e0a6c2b682ba882b06b447380270536171c2da85c30b7a25844be893b1232257c4b887850732201c40f880911d60ae420a92b712d2353439d841b12c51cee52286ab804216f421c842c882b2024013821b0042085410b85bd043208ec4ae875b082a426c4378af104b63dc44b491171b82353220ac21b042e009c11d895d12e2160414f8a310daa0cea1a0c6d5068106ee0ff81ba864b086c10b919d100e07d44a78415122106b6473819b1a8a25f4355821b042a25844af89710f0a2e44384817f0a96209c40f88210fbe205c44e81ad064a3552355c97d11ce066c6a280270536086c10a896112be1e145c88709104e207c41087df102e22746aa88eb05724d842a19295064b1cec08e82f30d560c944ac48eb804e0a6c15d47a78f021e9a473c8eb11cd23c611d893a91cf239c4ae48ef83de4c22475c961069624ea473c21b042e08641c483870ed23e5a470d0eb21160a1c88048a184da25da3d3c7a7232121be10a8217043243ac12c909a8db70a6c8ed441586964a1c4d243eb8d9e4ed2013c8a1004e0fac36d8415093a238236dc91b056e253424d8950882b246c4a643eb804e24744a740279142009c33a82b7082a23ac1f582b711ce0d9447a44159142246c01382170cea086415a81dd082a24744e186db12e221bc4888079126121de99083c290df228448d8027042e19d410c82b503ba105448e851913851b6e01388a1056e008400c86da882b127420a45658f2a1a3a20ac21b042e0ce44dc834b13410fae3cc92fa804f009c48e88a11236273c4e5849b13a5009e0138415123a228448d856507d623c22b2c91d1142246c250849f13b510564508027123a246c47989df093a27b21f5c49b11dd009e45082150432036420a876b004e16ec2b2887710de25cc1f582010ace063495381b9027e34ea1f5c973042a08641f5486f9142247448d886f125a25a424d8970925b228448e891b0ca2278424d89f090ef0e44496486f81b210543b5887710de24b64968567277521de2dd83c91a7608042b3818d151121be10a82172176095c8804565804e159423b80270aca228406c8415018616ec3b587770ec60f743a683c30402063407c8021003221dc4374027804e170c450891b08d224ae23984d508e12476450891d1256036420a876325b524b61c8892d1266258449383a1135524ce4998919072e257a499c395075a248a498c21504320c02497c961137a0e8c4d5492b9142247449582c2925b086c10c83870712075c3b584149257085c10c86750f3a0ad40e792d8925310f42384925936e3cdc792492183ba0ad248ec511137d246e072867f082922864c389851142260c2888989122f485c48ac543257d244e2a29216921f086410a92a69143255c4c18395075e0e9c4c0898b114225fa486c6272419242e3c086510e71240617e892e91ef086c10a88dd82760c8a2ddc1970b75228610d8219077a4a32412c45317f919e633c82b49027006c093924c89ef13dc2d247378082176c6d8472785520aea321d1ed07f517de68c8b590a9234322fac5a511424be22e2c049012d170600d87190e3a4e922ddc21b04321c7c1c745b382c21bbc74744998bb60fea00dc01b0931) (q (ReplayFast.packedGroup 6 0x135c02d4485890a38ec17f8dd4890b0bec17e8dfc82d70bcc951400b8df2002a040c269006602040f0816a843f1d346fe41db890a136c3b2876d0a861d1c24284dd043e0ff42a181d303b606e427246a9a382216435448d1923a152c2a28b2e9177354c71d486ba3a620b4407868581fa1a12425cd911e4205a4987474d82d23642342c6971b8a176c8e9936710660d549b246298c52010401b8d648c5337940198d7688030104200882a8a5314a41ae8357157914a65368359175113b6300862c80ab015468844e58b12162c2fb88d70a8e15145af41e388a200340f144d38b1a163c21b819089833af462c8e6e890b3a1410f42f18d2a1a5c1788e24882318ec31e8e1f18b2381a1cfc58d0b163a4442f8eea86c316342c58e9b10be3c0a178caf91c150a864358b5e846f18a468e421f846e0d842c4821f18ee150c52e423786c2162410f8c770a86074c0ed8a891265087e2c4858b06c234ac61c85430b1a163c10f885f05420bc49188237098200544998b6308c6139426942f18b16163410f885f0b120e7a150c58b0b1a087c42f82e30b120d846958c390a860a8210fc2e30b12162c1b08d2b1872150c10f82f105430a8411a84e9263217940d542f18eca1db42a1821f0e8e24cc17181d303b6104417881b9263216c4342421f898e150c10f84c10b12162c1cfc3611a5630e4150c2a1073e31642428e35051a381a1cfc4ed05260e7a150cdcb1b3636ec14385230a51087e17185890b160d846958c390b1e24cc5b186cb043e48c48d484e5002a005c23182a109a736d42918dba843f24cc3b687650a861d3417181db09a6087c62c838f0785134e1b0858916c624cc61c84d309ca212c6cd44e58a86069c272484b91a2365210fc5890b160d84695821f187113060e981db246206e210fc21f073f387c2918e2485e316242c583611a560e7c45d84c90982148c77b82f11d21130678382f11d250e7e70f85231c4a2be426488ba86c30d842c5893509820e7c92f8b4889832ab452c439f8b160d8c5e6854716190d8649a858b06c2212c4a6836312910d8649a893b073e13046698abf06c2318a1cfc5430eda1d941cf493b8a8624ea4aaccf90a8a33c24a7ca410a8a28e249dc76d0eca3dda0b5c05702d524d649d8934929b33342a28cd492932f542a28bcc9277150c0ed92c0926b24d42c585470a3233c2425c84b15b924d628c8b52843f087c5e749338b12162c498c92f1a6634ac2a48b62925f24bc5b3854516c11396272876d0eca37dc3a382930d9e1eb46ea492f8a8e152c69648bb917637f46ea82f11bb922ee45d8e9d05de38ea496c05700b205aa470c6950d2e3b0457c8e8c908f14c4423455b8ab64b12014c02911c121ae92d8b46854b0634152840510d5249e7e083071fa91b1e813828522591ae636386b90b91248e1fe8d18923f0bfc0b48668923b2cc42a48c7e83db009c0f6895292370a348744919813a252a488c07116d11b0636087930ac121be43781b8921f08042bb890d91e606e2483c2010371241690b8bae9207038c01641bb8ac606340dd48ff94b6125430542298086098c6448228907f20fc20b48fd81fe12e247ac5bd0b6a18ba30ec09d1281186e3b887630e05167630e859d0c3521ae2bb92f28037006c4354195803606522a8c01b0aa103ce00d80f2836f006c0db48f380364c9a093c01b024d04a600d812891e3006c625470f80361c3a475c01b2749239e00d927491cb006c8f54677803619da471c01b149d237e00d9352830f006c0c348cd80364d52459c01b268d228600d92b88cfb006c33e42d580360b52437c01b24ed210600d92889017006c91b4809803646920a9c01b02a5057e00d815e805b006c01645c9803617223eac72f0b3d171e17f88910faa4e5a2e1c6b30b4e237a04ec09d0032171c2da85c30b7a0d441a988ff0a3625da04ec019013a25744b0855706ce25da2ddc799121902762e385b50b8616f44ae809d11fd155e10d821713fd0ef61f08d67007a4b1a04ec21b042e4a1a00cc027003208ec40540198032086c10b9287082a202410a821910820ef4844809d0122267a1dec0cb0722009c136899b077a0eec2dd891f1346155c4ce484184ae202e10a821704321cec10b821910160a1c1498fd89013202400c821b042e4a1c1ab83451339202600c821b042e4a1c4c6834b131d1ec62eb919a8f173f1414690888eb7151c54f43bd8196266c1de89a88e77422484b828d1f8900664048027042a085c10c8019211209b43d8875b0696210200cc0270476006443780270536086c10b85bd04321e2a00cc0270476202410d821710de27fc00c809d04da24144d583671361027612e809c8033006439d486f8eb621061b189029017095c10b82190fbd202639d821704320064498825923321f7e87982851fc9006601080191dd11e462a4875c8aaf07bc2a48557051a1d7239dc73b0032008410b82151ea20264013879104da1ec428b88c88f63009c14d821b042e16f410c89ff067205740ea8769071e26c41b489048f23085410b82192112097c852478b867205740ea8769071d1d6e4ce8351120d1d4e42784a68e77085c10c826504ae3f8c14290f08d9b3f4c852828d21c91aae0ec8a048cb7175c420462984ba47fa2b0c7130ac1108e07184228b03045432d44078ba618a2054c1fd0151) (ReplayFast.packedGroup 6 0x83c08085db00820fec4198891106e1f64416880f017602042bf869702d603f447d8879065e0b3435981eb07aa08f40ce930d077a028440d40d18202176c02083fb105a203c04080ed0d0a0342076c1010bb601041fd8833017603fc34a85c681a3020408085db00820fec41988911062228c030807700ba110c06880ed0caa169c35940ed83b6016c3988669098601dc7398e930ee6395a068c1010bb601041fd88370fee0904030807701021a0c31886f3263603066a982f080bb04042ed804107f620c445188370f92163c03b80610b12028c8f1828d0d060304073805c80c302ec030825f01da111c080804100c20b2441888a30ba2047c0688f211ba228ac086c68723c50346080804100c20b2441988910df2043434a810100820184164882f112a174406880810c264c6c343869706c103b6080804100c20b2441788950ba203440768ef50d0e184c0d5811f0df23bda0d5c06104be02ea076c10100820184164882d238220e406880bb010203b434386110356004423d811f082e3c84004931b0b4e113a0d5c077148e3b92076c7770eca1a3c080804100c20b2441788950ba2034405d861301da06ac1b4810107e211c457041ab82020fc403b858908e233d46978091093a28f2076c1010eee1d9434783f10b1e11c469040bb817620ac08040bb81da06ac076882f112a02ec080806101a2174430b86871c6a018403b80470d0e08cc2f38f20835701dc6a980bb09ca38ea076c07701da354c07680bb03a606ac71a841101760bc408085db105a0f8403b858d0b1e110c5de8bbf128a10343f440ed905e2254080806101a203b20e9ca4700ed06ae08085db105e225405d8e1b0356018406889d70c2d06ae6a98076817702ec08041679aa6386a092cd23147e12746984101926601dc5238eb902023af423d8ecf09ca3b5447089350baa059c092808103ca16240e9858f1b5e11c407493c12132385a092c7770eca163c030868f0249059e31d847b00ee1ddc3b2858f0886018434780d10d0e27743f2883f10920024227410180ee291c49a84e51daa238462c8e6f1d9e36bc146863d0202110c03080d10a4e227c6c641019b5e3b3c2728ed50baa3164737828d0b12163c08080e7145e1a0c4a18211113d04066d7810118b239bc767863d051a059c2728ed5010206ac70b82110f82227c71e923b00723a8418a8de4842331647378ecf0c7a139476a85d5042236bc03b8a471d7224d447091bb0fd209bc2f685f905364bc472641aba3ce00ec58c416780ee291c75c80810b1e059c221925118d611ec75e8c5905962fe20b3c06102ce139476a85cf01a201dc5238eb9126a238423d8ebd18b239bc7678daf051a1a1c29384bc82cf01842728ed50df202042c78c6b0a2e1162092c6871a01040605280a3098102ee0408e4880ef06ac0ed805b00ee24740d580771ad6366c05d806109a6386c02c874d1baa0f840188d4f0102076c02d81e503a6163c26b84c31c7638942ed82f1093203fc954931b105a20dc41982c702ce21643ec88911c0e3d1425c91d1269a31640c087070efe387c07c80a5090e03bc47687a081771d346ea83f107c200c46a7808103b6016c49685d10996059c26b84c307f638ec712882d106e20cc17880ff238221643ec889126363d1425c86b3024a0b1c37b81810e0e381c62c8e1f014a1e842d4820f089e121c080407781020fdc03b86af043e1d341f08035041a02040ed805b09a618a402c84c326921cb4416883705261f646fb879b1e0602ec71f470b81de466a357c3f700ee02040f281d30e5a392412c8d9f01f2372c39b870a80ef01dc499874d1bc901de1fb8077126636ba03bc6af03b6016c26a808123ce1fd43e387d70bb20a4c01a81db00b6130c76083e701fe212c75e89eb265201dc091484b98b222f4737479b8102474478143f783b6016c1fb84d51aed0fde6af808107ee20dc3fb91e71b15132e04081db00b6385c2e892a91c4a132c57c8e3b02d6382a39bc2a905711abe0ed805b09aa3b3a334cea515f23a1a314c0810e5a0a4c772421f80c2099c724416b8bb605aa0d5c94909ca02040ed805b0356135426184d90c52087c3578517127619a476a8f071bfa03fc42546698de602043348de51bd61a5490c46698de6020439b8ec10cd2175476747378102176c39b891f1d2636ec54c879b06120694752493b8d5e145c10f894914d91abe27281db00b6135426c821f129206ac0f281d301f21abc07789f7118f28041b289fa8d5f02046ca8daf1ba2231c4a6421f83b6016c26c84d50c52130c0d584e5010205a410f86af1bca37ac26985db0d2a379c02c921906d248440778d94835713946c8895700c206ac37c84e51b22076c02d84d5098618a46bf86951275256624e8bac92af357c0ed805b09b235942618d7f09aa35dc31484e51b22020424c88370fb221ac6b78d711ae60c243d6494d8bb6384a4a4c1db00b6136494043f787ee362a49dc0811aee48646c8493587c20f8c75c493383b6135402d491d89aa385a46bc29325991db62bb83cc890b1d346ea4081890a020417187ac846f004c1294081890a0b8c03081ab0d5e0bfc11b811f046a3b546bc88370f7e481c10f80811b2108de24286af05fe018417184e5046a3b5490382371b2112160ed805b09ca1364242474d83b6136402d44e583b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x422d5c0631f6116a62d48fd50b9a3f4a2d4c5d30bb2408a2c5c1d703ba046a2c0c55105d9116e22d8a148aab0f3474b83228a6f1fd4272c0390fae1f1c6ec44c18f761f3a256c11102c5116e613849d1855113e2ee803f102111062d3863509721484234416d816602bc0b641e39c7a0b1c3e04167924e409a02ed2f90e2e17f4317401b89aa059c07b801b03c604043b3876f07b2110419684db08e61d1c6a9805d081a4d7c59e876f0ece1d1c75a8ea71d5e4a9c3978c30881b0f1454483c887cb162c1f2900f050a44921f2c28705263faa0f1c1d90bc6110418181e30ed217f40f3840c86071a2c8fa41e383b211040f1875f0d1a079c31841e383b2006c00e832d0182078c23982ed8c9611a20f1c1d9089e03020b3c4410092026c0bc816703a7398c0e9416788820bb4373801b0bc618bc2fe83e501364ddc0b3868b0d1a145400e832d0d560c0c0f18713237d0c0e3918302889f14dc23943e58882006c2f182ed0c5e17f49bb81670d161a3400e832d241e46fa1e3c13b06410c0e23985370e410bb622082e58a36026a112c49d1779083e94f8a1e83c728d4682849d1245059e2208581013505461ec85c10181006e26281e309aa059c0a8925109ca16f42db84410b8a012404c8205065a388400d41e389aa059c0a8925103c6389c25684e50b7a16dc22085c500920264102832d003703d4239801b10a60bb20f1c1e307c613540b38049065a11042e284e50b7a136c0a885ed0b6e12b49288099040a11cc07a801b08d22d5405982ed044a380c1078e310c7a38dc34a82e485db05c405d401b81e614f422d876f0035078e26a8167009211042e284e50b7a136c0a892510c0217b47178e1921a64334847820f03c6432486884c521960f9c34a82e50c7a113c84f41e3a4a2423c10790d321a243340f184c521950b962ea872f0fd61fa445188b90caa19b43418ed683c7175431d83e50a461a543f585ab108a46d40f1416789aa059a16dc0ff0605059e19684410b8a0bb4024809909ca16f417284db02a217f42fd8167065a11042e282ed09ca0b6c02480990b7a0b940a88555098a13042db83d9056e09ec1e3876f03b24d8430f845924a214f446885a90ea23a9a2aac4410b8a13941768049013205c42aa45a997ee0d945b8458f81e6116c05b42ed809211042c0809885b71354024832d0882171404c84e50b7a0b6c172c135121d0b6e26d815124a213942fe86010bf616f42dc84410b8a012404c91cf0a3618c42c782e502a6059c1e682ed05b60f642aa416782ce0f0c3a742e5804a0b922c7c12d05cb0b7417283c302ce0f322c6c0b308e5162e7e690d1051a427a2c4cc6f18d6126c636415189b61104024809902a2160628d86308aff152c2a28b568aab17f42de820501ea05ac05d88e3248a149e0c984f9831e00b20a8c32d0882171402484e50b7a026409d890f0bfa18042dc91cf02a2135410291ad0d1a03d419183270b0202ec1ec876f0e8e0f220a8c1df02a246b40b58323064e0dec17044e58092110404c851b081912362f18441091a012424244e18166119a269c1590235132e0e791e089830f6462f83dd189a319c5ff83c5072a09b4735827904f636a475780150b5e0a4c8d48e0c897b0f6c0aa80ba893334dc1c441178402045a243c0ef1f2512162258f3e889f03dc07a80b516aa006c04c8101032e498a215cbc5141a2f0c225887488234a14238440d8bc6110431743f781c20ad21fac2a90e5101be037806b0175078601b84f88247418c8a38f9103c21efc41b81231af2450a091c1e10f6e1fbc20390bb02463e4426d84c509aa457c8a9915705fe1a5480083bd0fae22fc6d18d5322b50ef601c81a723a1048e1de812305fe136c8af43bd8f9e1f4c3e888590f861edc1de84db098a13548af915322ae03fc34a88fd096e200429084eb229a4004077805b00f64464880864f016a2d542d2930b04f90ef621e843122b6451c0f0c26903c1048e0198169098a048c07f9152873f03dc05d4361870202ea197c99526910bc60729224859b02c405d41b58e120e940da42c9822a237a156c349171211641a78b8a801f003c488423d801e21ba10fc00f10250846007881483cf003c32e41e5801e15520edc00f0d4104a600781288313003c0c441d3801e4aea0d5c00f276d05b6007816c8343003c5ae419d801e32da0b5c00f2499059e00781a0823f003c3524117801e4ce2089c00f022d0426007874a8203003c91c40fd801e202a076c00f2425034600781088183003c3bd40bb801e079a050c47b00b213842534077801e244421540618b9e1ac444b861880bb003c39480d924c637fc32780b5043203e40f382ad009248e40a9802d0132044c21a9357089611a202dc03301de4daa007c05d00c2121403b805d00b6354c00740818b42113a030c05d00b6040401e80810bbe1d341fd88370fee479c6fb405b80ba076c348805a80bb1394040810100820fd441b87f700ba018403b8f211ba2479c45d405d81da0174050836080bb16342c5805d01da2184050c1010bb601041fd882d101e0204342405d8202176c02083fb106e1fdc030824100ba034405080c101da02ea060c1010bb601041fd88331122018403b808101821aca05dc58f00ee38bc08087310cd202ec62c839f0cb6059a05dc0771c0e39a418492508143) (ReplayFast.packedGroup 6 0x4b9c111861f277e109c0d086e3043d09ee03d8627045206ac08187dd25ce088c311861f0d160adc6a686fb03ce087c10081a101f24bb406a858100f9087e311861f0d1a1a2c076821f102608fc95341ab80f609ec71786270c3e0f3c3e586230d1a1a2c15b850f035509ee6a6801b00f6189c11482230c4618fc15b92f701ea03dc30f868d0d1601f40d5808724e205c404280bb11c6079c05982ec845300644a341aba7662a9c0d5864b0d49088e15b868b0d1a01ec39487cb04461f7411441c18382138c23942298432188c30f86fb03ce03b4326827a84471ca431392f7003601f62388bbb197a4d041a58717193101ee34682b70d06088c03e87ad235a004c00a92ed045223248d6804b005e354c08192e70bca1eb4923821501ce0cfc19c876906fa0c4418482cf0e9218d4700807b047e3e448a1910120c6457c12e81690bb6398211fc879112e2cec1d18b5080f708fc03d8ff705163fa203dc5d7247e20dc41887bf1146195403d88790746397a03dc1ed1f7601ec7ed423f851a0a5487591151ee21ac402b85d70e1508a66a992e7042a22ea0f6cf71051a3caa03ec223056e039c11f81ed045248bc10280f901ae4bb493683e500fa0b2c21e85e300b901f6180805902ca00dc9ac807c8453088c11f8229086e0f9421e82cb0c4a18840f6832902061f74973868d0d160adc07385b3042e4bb435281a1212a10f4346868b125211dc32580c106660e3c26c84d70aea0c8c1e48393254d16ce180803700b21d2c03f924b0f6a1efc3fc883713c64e0484b422983da08fc15b82290bfe296c5ca851f2126109a114c8f526ee07b4111823f25ce0adc11485e325160df419f42298452082407c80d725da1d2c9c442298a3e42542d9847683db088c11f82b724d62324917820501f2035c93683e50a5610f41658301006e059402c80e700fa1efc41b923f0f6a1fe410280f901ae0354973928f27220d2411482ad212e1bac0f689e3069e18723a5c30104c609743c59390847f088c15b80f525ee1d2c04888f50fd605dc042823f0bf64a1c08a88df016611c467b929b177508fe3a580910a55021611f884d010a38c2426c28d0526380a3f5c01b060a12323a5c44311920adc97b874b26c215a42218ea28d4b0f6c2e4837d023e05722e0c2cf0671088e46885c1040a03e4950851926ed001e11082231ec61ec486090bf08f6129c426885723821efc003807c8b8323443f582b70e5223b4494909484473d647ae8f250cb63d6a110c22104460a4c2e082591fbe3f743528fe08b833cb47988f270b823cba352c47b0d4902e623d8dcd0172129a499cafb158923b69bb827d215e007407c86dd04121d2a468c7eb056e03dc07a88d1012212f49bb8db691a30adc22193771c8d1fae3f588d111921f74312862104321a3434582b7040a23b407c80ed254216fc28688be91a3110c3f5c2b70e521f2c9bb827d215e005400e93bf12664b9c07c8209040a23442f1862f081217f43f548d188e22342499c2b726ee09ec13e819307b242bc496c5fb1c8904865c68ba917862ef45c383a702411b3613482630d99249e7e9828d21492476282891c92470a541458fec923b109c21485ad1d112446118822f0b5e0054232446388c24e64231490f94ca29ac1ad8a7a91fb109c21485ad1ad91eae156845906ca1eaa476c27b0b6e193447680c091f7137419348ed84f607942df81570de12386184833c872721e41c948d1993233dc1aa8acc917f17f437848bb840a1bac94748b98672232244bc395075e2d1243cc3ad07720e84656427984f609e42db91cc90eb21d466383a3194521d61d78395196121be2e980c6876b0e9c1d983b516a12186353831e80034dd4000484b98d2212665e835b19ed20fe1be833c90570f248de83cc903702c472141df83a2077c0bd481584020f22409c61f02a203f41e4481186762322405c5db0bbe303c87446eb826e2392076c3d9018203b437548018a962d2a3f5cb391d1e11ba067c471019d1c7e38f8e7082c700740b147e9871e0f223f2c45723891f4e007842c8eef01bc12747438e861dda1bdc76906f60cf224cc3c505ae12623e8c6b90e051f3e1e480c307851f0e3e18444819f0f242be84c3019d1f0e28592588a5b1b9429647bb8f2606aa3dbc95914151c661a68ba08dd71c642e446d18da21bac2e440238a8a008a359c6b319d51e6e24e8cc88ea732443a98ce48eff07dc4fd40a78b9e029a3bdd00710d63fca2b3c4710ace2d52297c52f16a91dde3a280c08dd34c2c5aa437d8dda1ba42e441538536009c1ee827306fa054c05d477384fe16fc17046978c9603020b1c02502c5029e34b80a68ecb1a9c390475386aa2b123a8c3b915951d360ed83208e972e5428f474789aa11ca348cfff1f761a447fb473787722cda398c0370ba2031a383c16f02ea02ea37bc6f721d51abe35787690a591bde8229117222a17cc34846bd82d23e42359cc9706aa2b2a091c12322b51ac67b8816920891abe36187930e911aae12a88f3101202ea352c5d7115e230a350c5030b49190e3508643168d1a861d783ad16bd1a4602086288d0b376c1d683af162919b623d8dc70a9b15342534669905e11ec3a9465d8d7a0c9a321c3b9198d18a62e88de0829b17440a68d668c33015c2f9937c8bf705c40bc80ba8bf30bfc85e45c18c86)) (q (ReplayFast.packedGroup 6 0x1d843af87670f2a1e6403e843f0d4a4a9c0908c73240221d203ec00b00921d843cc8121239210fc07a80f70ec21dec25e807c8fc329c45ec836717591ec67e682911ff11e2e149829521691dee3cc87950ec208a43a388c900fb234c03e4747810e061c358c52707911a460248121087e1d848e48767239e234c9788155097a238c2db8852853f0a4c14a80b9216d033e0908049087e473c97885ad0dc5002e03d82b71a9a1d843b387950f321e7434180cf001602fc14f8123a5ce1114295833d067e08dc47082cf061e21d4091429f81ce431487290d1053e3d9205fc0f7017e18fc2d682228cd708fc43a8089036d088e9788047240e0854090815d11e20b3c184830f003a06dc11f915b2002451c8a191010be2071e12f814c817f033c073883b218a43947ea90d11ace17c44178895109e184c253847b21ae1ca47ea90a7051242ec0e386f908ee135c874400b80f60adc6a687610ebe1e543cc879d0d06002c9738103088a02fc394822304761c5c32ac52b067e0cf411b8c9b059e0c2418788751f0e452482c928f0df205a456a423b820602fc394844525ce039c11d852b067e0cf411b82cf061221d40f68fff1fee0a7e134873084771ca422292e701ce0a54146852b067e0cf411b8309061e07b4358911500b21ec211bc231045e16b411b423984d2031a111c07b056e35343af87950f321e740058103017e1ca422280e710760f9418082cb00b2088a05fc44508e233dc6298cbd19e633e45dd8ced01a619ac24083af04d60a34136829f195e08e411d838f221232641678c9b18d21ab4808400b8d0601ec15b8d4d0f2a1e643ce8761019e039c07b800b017e18fc2d692f108a3114439487170caa3f7c2f986908cab0a3488d90ef007a12ae2f9825f0c51114631f85ad25e20de6238819a865f47a49ce419b82424be484a40bf90760f947e690bf0e5200f46b38471219220b441b882f106218ec05291c10f92213c4518451017e12ac32a85210a8a066c2be90cc801701ec07b8683056e35343ca87990f3a1d84067832f0e52002c1bc8645240e18fc2d684e389c617c4348d2f1008e481c10a812102ba473c184830f059e02240db823f1fb6097c34844e385c6248c8128fff06120c543bd8fbe86f3002c03d82b70e523f4c2f882cb183620ec34187610ece1e640e3847706f211f6756861286f31be426b8fd6838f03d407b84e3212a18142b88155097a045447180b306f248840cc400b80f60adc3948683051a0a5423e8645240e18fc2d685cb25e2071c3a39115224243b4184800b221d1d1e2f88645051a359c0a6882f112a184c37c825f21e9071e171911d222e43c48958d6706120c5441691112092203c0e3447d8d0601ec15b828d0e52039c41d909d214a00f46b385f10a1e20bc44a884f0c2612ac23e84770df2135c854447d8f321e5415b878a865f1d840738471065e17343a386450c7e16b4978847d0fc2405c7f090950df2097c9e247e1a3660044409447da40e1d8407382950fc202e423e913e8fc30a34073803d1ace1f84287474781ce1fac7e58fcf23661d1a3f5c0e70fd602e486047eb851a039c01e850f247e1f86417884f09561e2e426848198a632f467c83df95e248741ef432f865e18fc2d692f1090219a67f180112025120697882950902196c00891028903481c8a5847d86120574302432f9fa6435432d90c2824314ac04888c8819f039c10e8121019e111421383e522e21ca41974427a6b63d04222821d05b20cbc394847f0fc10cbe23884270357099c5dd40cf82423d049ad821d01ce06ac1f2900f22c21ca41478d6708e245b48a38837105e02943e4884f017e12ac0cd83c9019e45bc96a892e83573d049ad821d01ce0b642f881ab0e520b2c132832f0c2d06ae073821d26b60b64238847d201206ac80a447d851e215a16ccfe72046459c3948d670cd245e2090c0e7050e0a4c23e844505b240148068f2f04ce048216cc2d905260a44143935b043a1204394830108fe3fb2240c47109021e2a23fc267018d11f61498287043a11f439483e505963fb402185f104ca18a223ec47110f20a4c14880e72016401480680432702143c417847f08fa213c255884d18a632f43f58bba90f30a4c14880e70f16215e240884d81224252409cfdd0e8e3f82240cced18a632f46798bbb090612043f5c25b053d1e2e803901300861d1e23d850e8e8302cc07984688e2f403414691228c6b18d413e46e38e8e1022352c63504fa16bc3a383188c6b02c449645b38066247a141c2831f21153630f93788a1f22bc91f412182420b8c72444e38032252a213cf9b1f2a06ac7cf43939ede3e6c0088f9e84f70da41b18b4e8023004423d854c844748448cd821f86d20d8c66241c18e820f220d5c47b115e4e0203ece4511e101ee15b868b0d1a01ec313861f0c4606ac97387dd045207043d691ad0026005400b804b25da01f437f86fb03ce03b419f858103b62914409832080fb070492391ad00260adc976807b0c4e01f20e0c07b0c4e08a40d581030fba088c311861f0d16109c1c9827b03821bec0f384dd043e221423589068383109c1c9827b00f6189c11481ab02061f7497382230c460adc0e086fb043e4a3c0d08aa725da11d2213c07b0c4e08a40d587dd04462914917821f0dca2a9a1c9c07b0c4e08a40d581030fba) (ReplayFast.packedGroup 6 0x1ec47ea80310d224a9c3e7838f059e0b5c1e6829d0d9a172c063401187c62d34008806f00fa0c0402c87b11faa425c853803124ca04cc3da85cf0ff20b1c8748d59099e0ca486e810501fe42c48cb903480fb01bc39483930f62033a037cfe70e5208e2008c42721ca3d9439890c4800f02fc03d800b0d1e19c43378d4d056e1a0c0738007248e00441f29233003a4d4403785cd00fa3f347ef83df1e5d01f62e682931eb60884847406fa01a0a4c86740118d0601ec15b8d4d00161a3c3378671017e001c923810325ce1de43b580e7002209449a88013003a01bc0d09233040a0c0460d84990f9e0e3c167814323161b3418540118d0601ec15b8d4d00161a3c3378671017e001c92380e700221ca418084991e5207942e685f11ac61dec0008fc5112605943fc8d59065201364648517154d004602685a90cd201f40088fcf08fe3cc203ecfc508fe3c9a026c2930172028403e866d0099001e973877101ce1114114800702c6088c38b823b046e1f4406186548477173411d90051fbe1a4c797423b8b9a0a347b9822121dd088e22280070452040c3bc876b0ee2088c9a882370fa201bc06182090475088e9738771067e14ac553861b24624a3a110c0310265066e12e924a82c709ac39490af23b211c407c80c304120c32003c44501ce058c1f28729246611c400e8bbb197a4d441b1800682c7039c0b1830109323f24366873082c71114394923308e200745dd8ced26a211ec110804c817f01ec005868f017e1dc49c1807b056e002c34793ad017e1dc43bb40cfa12e004486b40bf819e01ec15b800b0d1e4eb43bc87711a9a1a0c073816322e2403c8839161007a17cc2e883fb0c520b64417825b0b2222548688613240e1bcc06180be82c7033c03d82b700161a3c07b86710ee21a0c0b18645240e030c381822282c7033c03d86831076058c7f382cb0be2066c3798613113220d46b38fd51e824d220cdc16300f6033c7f385f1059620ec15b800b0d1e4eb43bc87711a9a1a0c073819b017e164416c8fd51fca3d043f542d9a65a359a0cdd3ad0ee21a920b1c07b1076033c15b868301ce1ca416c85f102c61bcc3098899106a2154253847b1e36435a0b1c07b056e002c197868e819f01ec005868f0ee2058c9c1807b00161a3c0678163248e0f9415b866f0ce21dc40cd8fcd052204847fc903302b9066e3c5903302ba04820b1c0cf00f60adc005868f275a19c43b8868302c6191490380c30c3603dc2284163819e01ec15b800b0d1e4eb4341883b03361bcc1bc8fcd219e423c85f85f302c50de61499005201a3f7c02185f30fd50cbe39493ad0ee20de2067c0cf0a26033c9b084d5065d0ffe8e78120865f033c3f4807b056e002c34793ad01ee19c43b8868303360cbc03d80f50d1e19bc3bc82b70a2218d2067c07b00161a3c3b880cf2706033c379807b00161a3c34183ff08fa191430d447d90763f2424c85f108f90ffe15b80cf0fd23534135872908e2145c18641638c2626546b340cf8fd201ec15b800b0d1e4eb4338866f0ed61dc40b19247019e0ffc60d4499924e0a1c1498fec87ff0124090801902ba473c1ff85c905a61262067c7710e52033a0b1c07b056e3534005868f0fd219c4337868302c6066a240c28d222d058e3b893ad01ea03dc0b1832f808e481c322821502420574167830f061219ac197828d09c50cbe37b911704be43aa0b1d207275a1de43b5877104d61ca4919939d08e2007405880bb061a02440b1832f0b0e14042564163861205742808162861b33cc2408cec83371fa403d82b700161a3c9d686710ee20de43948c1b024200640cd815d08ee1db418682d30bd621023f4c07b056e002c34787e90ee236823f5c25b0c511fa69d687710d4a1dde0248121087e473a352d32b03351a4e01b81328c3b18747a9828b1ead187614382911ee118661308730869f0c243f440198c3a00644a991c9069e24fa23fc03508fd0f7e01a8132853f2ef45c38ba917860f7c5e44239a2f2004488641e5850e17641498fed04ce1a92099c2610c3102e603e80a100620c2a050c0b921a901f605c8f5c809b42447ae400b80fa4b9c005924700f60adc3b087670f2a1e6434180e7047202847f383e506021b34026833d02663f5434880312176031c2e585cf21d20c3434941339e7a21ba026d24700f60c04366810325ce1e643b388c9026614ac15692910e0e032c095804d11990286073924702064b9c394829f067a079405090d1201e0a3c8a340a18eee435c8728fd51eca00c413480a08eef1ddc13182651f5d1dde79e877720463ce42d480c68eef0a3c8a680a11f210a7e10c852b1192081494887070eee013405680d7169a0a7a3d8c5d31e7a11fa11cc07d0016491c03d82b70ec21d9c3ca87990d06039c11c83e506021b343bd85a90d4a3f4c06384dd23151dee149828d00624294185c5cd018d04ce03d83010d9a040c97387990f2a1d7c464852b055a4a44099830b0fd11a961438035018e3fb211cc10325ce491c07382190e5208e40f2833d0a562324102929101f21ddc02680ad01ae3d4414fc8e5055908e614f85a90f621a947e78f251fa646cc11c46a585223ffc7fd8f2b04ce46cc050429f853e1e2a0f2c377102a079225ad2a7096a1a46144828f214d01f600580f501ee0adc6a687990d2203d40059247056e))) (q (q (ReplayFast.packedGroup 6 0x1052379c58518e100ae1cc802a829f0f540a74271852609c2375d1c911651b468d7807c8d73127456c46b194421e6c66746a599fa2f3a349c36914491a4600a921a8cdf1344610466d9872285c24e8c32861b0c349d1446988e211a4335c55f08ed160690485808c330d8c54c45f78c3217da334c83f042e0ce2333c3671611195600e82528c6b0d941b18ae88c3324cc1b1836919c917de5d98be906ce29da2f8c529171917b68e488f08bd728dc3a945a9822a02ea2ced329263e47922c0cabf06962aa22bfc54b19f114760918aca8a1b1c6453e450b872e32c223fc6d101810ede5ff847f17ed0e4e1c983b718450c3e025830f045d0f361af84e118410eae1d58a82822f0f3408b83c489c70d8c1a58a8089c30d5c1b2845889a32c9c1d88c48899f0e5c60b447f87622c5a1d5ca91076229321d4cc3107622c7a1c9c3ab07522ca2194cd150e910006194800116f20ca4000839300020ca45bb93a100020ca428b8b788653000423f83290a32482a194c47f0651129e253826304ba422a253cf5704ae3da223fc5170a36000460c8363150911f623e90b904c63e3a23ec26504d23d5a228c4511f1e097487f445184d2097c7b444298852422c12f90b88853099412b90fe884f04dc095802c88271e7434743ff831e237a0cac68f0cde19c40ca43e981424be21f1cb7706b2298a1efc87707990f6630d868e872714645314379a5ce0cfa1a4c4dd02650cbe25e80b311bd09e61ec827886530004186c30d18420d8c547430d86ca0da4541430b9832300c1a68a8485af135c23b42b791e61ac2156cb7714c60d345b9429f8f321a3c33786710d72186a14ed25324c2210210fc21f157a0d9456a42899f0a05a482b42838bee15fc5af85471a2509f6129801d0b01082610480f884f3026429385fa8477032c0de81bf008a23ca11cc1d5016e202211bc3b5165a0ebc59a422987422cb2111c395075a2cfa110c2cf070d07961b383af14f9071e1b393a8836f0e140d0c11505c106261ca83ad1655058e07984e0828704fc0db4133a5ce4a3a091cbb906a2325a090c78324dd04160818906819f17443338612818f29dc5d9834d173501ee167857080df1bbc0b091d52392172464682d7078900a61f4802906ae0d7c564402980521162029c049082500be96d851e80530da41b28a96803319d49d6401186921eaa003c0071ec9003e26b874880171d9c3bc868e800f0a0c7bc4001800e01ec00587990d1e00bc03d800b0f321a3c338866f241a1bcc00080a1056e001c52d868301ce003c0638b4d1fce0c042ce88990f7a004402b87df212d0046932807f006a3f52007d233003a49642858bf28017014c005800f245e146448e8006801f002c02980070c7e011c04885ad09a1002e0298205000201ec05082b7000e296c00592e70fba040c5a680f9001e035410292f9251e006437582ac801701ec000805300163f9c05082b7000e296c07a80690122210c34787670f2a17ec04680190e8e23cc953802904be1a12005c205000e0adc39487cb00161f74008850d00dd002e15b87290f96001c048800b07b209e205cc0690872363a038c4712129014e03d80a1056e001c52d88c9172a0cfc97380710fc61a3c3ce84390a3d000603d80a10002014c05c87990d1e19bc33880c78e0608542f386b90461014e102805325ce000400381030fba003c07c80d5042a4a3c45d87cc8173014c973807b018e02863b093aa80ef2e54464406f82061f7405c80f880a70004003863f008e16b428e400180f60adc0038a5b01ce00043b887630ed61de4338867300de02847948077019e10c478587c30596014c92540cf82064b9c33987790ee2001c0638205001e143492c407782064b9c003818900ee081428180c6814300043398007056e48cc00e8bf324b2142c03782b7000219cc0039233003a2fcc39492e70ee2296c97e80a080df0004003802f8872210a000c07b056e001c52d868301ce1a3c3b087670f3200bc973810300de3ca478584990b9a031c0b2922f040a000400785ed245601da063c2b7000e296c05fc33f119101be017807b0d1e1e743cc87950ec20adc00387290f9601bc218872925ce296c23880a08173003c95085b7085d028619f860480df09ac52d8f51053d00be03d868f0f321d8415b800714b600bc21a804907fd00be0378007059610e4017407d87920f34167838e805f01ec34787990ec20adc0038a5b0d06039c03e87fb08f2143c01783fe80fb1e6415b800714b62e54090406f800e01ec34787670872002a008c10301f201dc2db92a08017001c03480f501ee0adc39487cb1be610a42db827d016246dc722400780f6002c34786710cde1dc46a682b70d06039c05f92e7000e0044923844502c601bc8b8900f1f36458489280310ba20a240999147220e0944470823680df491c2228163042a1dc4073806f046e030c3e8812280df491c037807d1fca402430c8f3880fb491c03e80a10ba2173c88f916b05121f6c8a140a180624e6c063407d8be2491c7b781c71f2901be9238faf2046459c89480590512456c3ed84b127364842008c07b017e001c005868f056e1a0c073801122e2403c7cd90d107ca00c42e99233026600749a89106802301ec05f800702064b9c005868f0ef21dac15b868301ce00441289351003a068491983011fce) (ReplayFast.packedGroup 6 0x654289800a874f1a4c3ee4195a12a15a400540fd8f321ec2005c00b01fa1e641ec800b01fa1e64000841503290a7e1d78a60839b0e0c39041098002105414f40fd80161bec34587990002105415d80c1057203f44ff8475023e07540e681dd11d6193408440fd8686002c37d862300021054345861f057603f40a887990dfe03041d383c9214616021d3c389235a103c00b874c8713218427043618c7a08aa1a3ca51166e29541aa8b4e80ef18f434d400b801601dc28f420f841e3302144c577189d08e60ee823884db0ee41d686b2834703bc50440e1960a09b4583400b81c20004222800b083a0ae446487630fd105ce0b98d6680170384050800b212a11c493183771021062e6678ca91a61002e07084450002107415c876300160ad43d588c880170ae400080e1083a028468a82ab00160a2424a92630c9e02d497f818b2326119c568856312ca073493e80ed03450a2684a856708ed002e0508d15001600041a380290416111420a836105110d1e1a3909486c3107c20d849524c6193c05a858706c20e242cc804b2562135c1904361895a0d821a3c86b08e10a267a888c90bee48043e583a681db12fc62840e181c203b484a843703da4b8c3128231235a005434584a3068d07b617882b881db1a2c34686210c4a0aec0708231081e1404365909505c6000420a847708e2475c26184d70642047c2e4883b0822115416780010d0603b438b881303da0da4593897512f2311c624869f182907b6545849d150d03b60768759028220341dc83a3160d03b60768369028207b445a83a11975050641f81410d7907b61dc83a31685050641f816903d903b60768a0315fa127457540ed828220fc076915322be4da48a140ed8ca603b20a0c3b90746294a076c83f03da097487e92a921f50386346868b0052232415c8141212a0dc400084150c42189407680e1056a498c97e40e183ba038419f93110ed2477c1e44141886e0bc401488c906e2000420a86210c4a03b418686cb10de4254171846d24c60ad40708141262208fc1444877893a2f6243ac5491a8d21be26c84d7064d0a262538759051239247ab816920590d1e97f82ed068d21ae3358b54901b284c5ed849d17d51b2e00084150e1e495a35dc6bb0d9617223dbc9ff068508ae2ec880d04551a4e46383630d25147631a8ac089c30c7c72e8326868b13845d48b8d06b62f1a1a1c34506863962286cec903210e9e3ee87b7093a0e9c5ec44e38a3a143427147218c9a1c8242bcbc50ca22f22429d23d0339213e15c884d81b2082216ec11105b9210e15c88418f3a4bba41fd0451f760a3483145db8bb613e241ec249057120ee2e488bf0c311f4e2ff87d2904b125c22d44e189c233141af8c60879b13841e68bf6902b42847e8828d21b909de13b82b48d0303040ce8680902727e41b48a188e2f24e45bf893d16062e145ba869f8d3e1c5a407ca8b26962a323f5c49701c64bb22d4c5a9151e0d4c54047df8cfe1f7a3f4c7ab05691f8e5dc88c519d51f7e07282b48fbb27dc508836714150896506822517851eae5ca81dd24461bb419f47898a86485a3acca7713ee1274538473f85520ae2003c61d000d1b361be833a8c230ae416180d9056905760ae926a89f33f5c48d90a8869f4c2c15e4347869e0ae40eb82b483330e040cc42998abe2092090c65103ee1e242a5829907721cfc09088810df21d644544343868e0d0a1a2c34509f22a5c1a58a9489f30d8c1a88c5687db1b3418043e389362aaa1eec00114350e2e2ff862c85bf044416f43578f560d5c1f1438987120e2c13984f885770f7415cc2bb05710bbe1f6861105de0c1c88947cba4c612523e1d30b0ea519e614790228947128c2344531a60a456a176c47708e214c417644e5a2ca1cb486f4275834e1392076c2cf01da1da41be827523f619e225acc1b0969107620e82c28577000415d45698ad211da3ded33f09291ec6000841da5de0ae20d9c41d08aa17220d8c1b3036202ea3a4c0c7173a126c3a445a9a38e0d446054111822216a23cdc95311f20d9c4a0434394ce0d0c53546119cf242a21aecb79185e1844616434786ba0d1a323c6470f35118630c84608f572fdc53f836316e11e6e54d836318c5116622c8b8d0c2231ba3c9c61908cd0d5e1ae835715050d161ae8357068a2a92381c7930e051a5e5608ac709362b12323c35d06ae2afa30cc6470d2d127e24f921f147a127469045f180a61232294c5f10a521864630478b8ff60f3c33d8146805300a4487878b06ce2fd23c5c83d176d1e0e1dc83ad18cd192624984912616073c0ee86488ef71d9c39443a987523062286c36306962ad2271c50d0a390ab627182ac895f0d8c5c044a38b6e16bc2df8410876b128c53c83b51769128e25784a2836b2f245d28bc3036a2c2a3bcc5b70b5e18b23bbce4511a617b23b6d341177510be37686ef06fa11542174767a6161962271c4e318020d44541449f9476347c24f8d2e8ea732fc679452f88e214bc23b474994e22e641a68bac8e8f0ec465145818b022e5a398c677092d1c665dd8cf70c2233d21dac36717d9087e10f9388874f0d9c53841518f320542086c5cd02190bce179886a825307fc094418983122c6a1c9c3b5072506261d381888e2f07c4902448d891a006a2adc7970ab506de35381b68ab310ec2ac46f78002)) (q (ReplayFast.packedGroup 6 0x9c09d82bb026604e409687071232233209dc055091204ca013c515065e04ec28280010206024428d802706120c5c1718215011a021c1c882330b5a16bc1e7881b02c607542828091011a08cc2d683cf0b5e000431881d903ae085447183ff010e01540b280e7265611dc2388543016612b446f865f269e03ec0cc81b5056e3efc834903d20de4124841803d07c2017c14681e2856f172c1fc91a722d244c401c8db0836b097c1ae81b5080240fc81c828d1f6d06d67ee90ed051a44120ccc199178a2de45e08bc910ae1e9a0cccbc70df206d208ac0010122075428d863105c607640eb805505921384471811502331c6424c4027865e009c08141158c6224c42be871909c9009e046808703b2075c0ea820505720a6c01383ff11c60adc3e786cf11ba046408a87450e8606641fb83330709046609d850500aa237408c84e88593015423b847109ae02cc47b82c911b90cbe08183c305720ffc14d802685df30341ce8b1c85bb169415a87df132104d61cd822880ab081402a828301220234043813509aa13844864283826a1bcc26a8c4e80ab0d2407a805505760d2404883190b6a16bc2d68001011a021c28285150bf60f3c0b1c1630ea501561a4840300aa023411941fb85a20cba070c3db097a04440cc4055898a13741a481710a36141426a85150806023404384db040a03d415d80bb00aa23dc19181110b1a00b202ac05501c1059e0fd8bc281c303d40b88205057602ec00080910436023404386e30166038424292d1261648cc54e88e702ce0a0c28e40e181ea05c410282bb017602cc070827f16a9038607a8171040a0aec05d80910002039c0b382f71a0603841af842a81c302cc3b18bfb0ac20f2a02ac2bb01ea0004048821b011a021c10287fb0bea1e2c2d2842d08da114c2dc85bd05ba09e4931858b01c201540b3c45909322fe202ac0010a3a2c8c5ad805481c3134428e8b2305de2de40b380e109f21be42d446f389ba05ea28ec9010a39134622c849916e10ebe26883af075a2dba365c2bb0175173e013829b0571059e142828702cd14e629c90e50baa439a29cc5d30b9e173487441998162066213fd35724c609fc38d85388d670814355c0f90cff036415c44bf852a3f4a24cc4991fcd086e2f1867e8233046410d885f040a12fc46d88de8cff0e2c24643ff83260ffa0fdcbc10a8e2c2a054c0a903f507ce054867f03e6288a08dc1dd0236037a34fc70f1a291a4e1438ff08cff02a40fd8ac489632004484414f829e2c821fcc4b107f108de3c1823683f707ec3bf414f980a30dc61e814f186919de2a58a40849b09343754665929e28ea329cf4320c2099c8164635955e4e522c5c2b50b160fda2d9c44514b6002a2abc5570b650a9637b82a48503193c14040ed8ac603b213bc7852601037606e82768c43105400089d28c07105400089c48bf310540008950838f0d8c0e345db842e1aaa0f2c36503c90cbe102832e84fb085c13e45b38dca1f421eac3d50de516a65f2854717d1107e33f841b876611fa1a3c41b16da2dbc2a28b6a84db09b41a343b3883e12420dec8f303790e6e1d9818907362cea2b5c13d025e00b220dc41b0a96151c6a441df83be30422b4c2390679159e3de87de8453062462d822917ed0be60778f6685ef159c17b85f920590bde17c82f7206d0df63b0837c8acf0bec17a82fd20c9121e24390028a3b265c840449380ce17120b1c1d702c6124a1c1c49514b60e0a285c6772389138604e8946895b075c24b874089471744759449181be125a23fc02d01be1f92236c603079d10760778efe883721d46a543a597e22fa42a58b128707124c24880e326a10a8615083830e8e0dac1d282a087cb28345e284a117850f36332888a81bf037c48143b1a31e33d21c2c11103b50b7e05d838505bd06960d2901c8707142c663437d8ed21dc43ba847e86b74c2c8d187de850302d41c18280865304d493c42cd86ca297a094c249025107061e681c0825305540949278810b18d466d83690a39002e042851b00150aae345815084471e5419441df844632945a441d18762485a042c00b010a028497c841b0a5507065bb8b8306b62dc20abc041006e3d0a0a9c37d25f10216005851502a6021420d884a82a7002c20d81c1010a04ec0a940ad815a0b320a9c68b000205ec94184cb03be055c23640858016106c0e080850d160004244817b2506132c0ef81570fa62092042c00b03821074042800b0d16106c0e0815308ee11c40e887c509690746005872924c60aac0089287070212f2042c00b0d16106c04281538bca46b41b6862f002a4ddc26585ff092e11a2042c1c10836002c23b847102a60594282813b09ae021494187d307c9054e0e0800b1bfe1ca43279263055621bc40d81530e0e01420e0c1c108360d120e0c68b039e0ae415a800b02ea106c0ff81d10d1a128c0e084ad0bca46b4317801510a512b615c800111aa498c24a8471278107060fc819d06fe0702251c1cf05720ad40ba81d1094617948d6805d0c5e00542ff819d092e0bb430244a3864e0c742f081f900ba06741c18de90c090f9618082cb07ca1d2c01b8e550f7e20dc9c085db07f511b63e984972781107609a8c7d02f5106e28c800a853f106c14f8a5488370eb43a844118df2173c2d943d98b5215aa1d4c6430751065616986cc8017) (ReplayFast.packedGroup 6 0x41da878100520b8c3848399233a208c40f882110ca227418686511216051c03088b70cbe198c30880dd17b101863c080610cc217bc518414797be009c2798a7a8057023c0138517119200a41b88089013a00b4029802b1772009c4648b95175e1b642c2802900020ed415c830d0ca2051c0a68ba3074602b20a6c14d04e60b3c3b8876b23b9051e000865f0cc618445d680dd816a051a056c7090f0e28c445688cb0d121be439c402b8002009c28b83b50f0e023c464802906e2022404e802d00a62e541b38a7d14e61b6415c830d03ca19440568611029a09ac05a8a690056150c21f83fe815b2e54539858507a21dc432f833b058a0b3c53487091462223440f881904ee070c1b9409d813a1e6a029c0270a2e00a400080c300a608643084053804e145c01488c900a616fc2d8819480a7009c28b80290186000430882b9004e145c01480c3011e23241b88089005a02d417780dd07ee014c7ba86cc80a7009c28b808f119200a41b88089005a02d406180f707ee0cbc05682ef066a01c47ba80530c1a0d721ffc46f21290fde923807087b3009c000869686bb172433e80dc865b0d745e54303804e4252114c1250d620d94352414d804a005413983f6812b18c4945800a80cb01a421a809480bf3fd403290b300be44ec0a690f904b617cc2e982290c2e226c3fb8c8b227908a602f913b0d0e44f202fc14d21f208a47c1805700ca42cc12c805f2266177c1ff921080bf137402f422987f2017e02f8229065a3e0c24091330866178c2ff83050606140c286432d8452017c177832d048a11c2114c05f20aa053487c8065216608a47c182ef048a0f62114c22920aa053487c806521660964240913308d63fd489e913901de17641498ce2845341540a690f900ca42cc1968f8304b212048998ff501de44f42ec82930006069c1144481829a43e402b8065216641542ef8d86865b41540a690f900ca42cc19683d9a266177c9c088370fee0f62234c479277d0ffe0778ff480bf415489e8065216617640a690f9226a017c01f82570dea1fd441a8d871f06123491f913287b3095c37a417382e609ba0a6cff507b244ec15c82a922260a6c03290b3029a3e0c95a91d50ab21234899913d04de414c3ff43d9a27a0ae4154911305363fd413791bb113e0432121c6e50e05053615c814d22790266345849080cb3fd403287ad00ca08d4899913b0ba2090c7c18269013241540b480ef1cc1090e0329206813301943e64097812e009c04c406587fe090c0328f831fea44f42eb846907b221b2234c0651f0611a4134913b08db103c1904469a27a3fd40328f83048603bc92543d982d21c2a1e3c0ef117a1ee4932424380ca3e0c7fa913d00b2015c89a90f914b6053614d8f6d0e7e444a032cff5227a090c0a68315225e0a546a9913b00ca009c3438b81151a0d8c60f40659fea44f40a68315225e0a5402383c7192a024c03283390136145c1ec43c7829a0c541e343f985de36f20a6c14d1aa644ea0a6c14d227a090c0238ff5248e08cc89985ad07f220b48dd846921f24bc439f829b04de444a234c25f08b31a1c5c0414da27a3fd41469247222644cc39f90f90be6097c343814c8487011c89e8ff50d06090c14a828d248e46b48979113226644ec39f831507b612ac87c42439aa6011c1198459227a44ec2e686831fea17a489983f9105a20bc41887f9112a228c8f291e30cae44dc88985a10e520a6c12182a921f1090e12f82431c82185222cc63f0bca16bc2d684590f32155c0bb82ac88b30c541e3830c8877015c925440180d23b421ffd24722650fe66bc905487c30914246439f81ea0e7a1edc041079700f47e143b98ec224da1dbc66904aa002a1d7c0012516026c005439d8e2a3c721cdc5e309d90e4e0238e66870b4bd49854381963e0e0428c8a4c87032c0c1b18b1c86fb126c5ec435f86be1e34778435f97ce1e1c5f442ef85de10ec2ac80010a0618c21aec0270002166c1b18cd086931864340432f87b62322177c44305de009c3b643178c8e2eac5378359171d0bbe00084430ef2009c72282370be211a2164c7b700510ade7dc8fc1050e3ed213cca29172108de98582b88453135489c421b8076089a102cc2d142a128461541fb802e007c04b411b83ae046a0f1c54926110766240915a839b178c20441b5875e33ac1dc8b4e834313fc47e418987420eb46534135831204d417782288333009c000880e830f047c0e680c082e3223c611416385fa39220a7c1d713764ef2058c0b119c904ee2d48b128273086c9c1412d8932097c132873a822b1f2c1ad41119016431a070c14f187102c666d849b19cd024614a8f56811b02c408883810ee5021e1be84fc804f1acc15d80f5004e02442fd84e1030d003e3b08769001e4c8a02ac393010d009e01380cb00aa077406a80d7114203d49474087846e0eda02ad37f004e032c043812d0a3214142fa800102ee145402a808d0c8a0c840fd84710f860ae2046d37f004e032c0b8808707b6238c10284bd025a05dc28a886f063a343c0708114810f04b428c937f011a009c065808704f205dc15d85fb027219740d0831c8273191431f83210b620682096c5190a0a4dfc09685f5011a08bc01381770a2a015400082b92616162417b84d708ee1d4a096c51b0021009e096802701ea04ce15d85fa825b)))) (q (q (q (ReplayFast.packedGroup 6 0x12e423c84eb0a92151429284a90b4a031407580f1208200241ea8246832b02047a78147206e421412d8493208102060ca90868063029401880ef0102393a0cacfc3210a491c81b818f8526099c22487ef112a042a0afc15f209a3f0c843863d031e3d3c0ca906b006e1a0c146869a82bf0654835815f210e063c7a7873f1f864104077843a832b057c843818f1e9e00047e19247206e0a4c0d1415f831e3d3c131903702be421c0c78f4f04ba410434185d702c21cfc826418f832a00040be818f20d506560a19085028e099481b419382863d3c15c829b055241348438f6d1f8505160a19085028e40dc8438687028a30b2085c5d30d0e042c138418fa10e063c1229070831f051c81b8143210a1a747e1418582fa10fc835417d82fa421a0bfc2f705ce41349dc805e82fb051c81b8143210a09940a38113206d051e0a19085210e1a1c0a38047028642140be8097178a019c12f904082fb051c01582c2828f050c8428683248e41ac0be904d0e7e41042f9814682fb421c0a190850b9a1a0c923906b02c318f47e183db051a22aa0afd24720d5051e12f83db0c51050e0a18d53206d05161498fc28287421c079906b0086177c1fd882d2376050c82092f700ce1b7414d904d04de3f0a0a1c2570227235c7e140f385de0f8206ec25d2081034e0778e5281a310b424b40bb839e06e2040d1c11072016423d8081082d01b62d287df00da0b72043c15f010d02de7ce85a5067502c631f800a815b199c589409d85860ae433a82b4811f1bec155408984b61a72030c13f064500ae28b806100560da4056808f000202c2015c08901ea00ac9a7809d011e14441ec408f804e145c030836506c6023c52f92ff212902b607a808900564d3c04ec439092d023e0308365004e145c1b1808f011203d407b832f119200041da8029013a00ac05b80ad15e616143c783d30dfa207c05d802d10121bac52486d50dda2bdc978870d1112198c3d78ae8817700040138517076a023c04480f501ee00ac05b86fd104e207440f839703de05fc030836506c60cbc4648029013a02b457985850f1e0dac1e980bb15ee236c0a281c901a20aa426680b50c922a4c069808481a3163c18140bb902e16141e988c90e1a485496582c504d602ec11c844710e6037205dc8c9065e02ec19e80b30daa0e0c4448663010902b601386ef23aa058437582c50176236c0be88f315ee034452f4061804e023c04480f501ee145c01580b7013a00a400083b511920cbc0308a6b015a29cc37791d502c21bac16280bb11b605f44798a751496034638683970dfa4b941b940ad8002009c28b83b500c229ec535808f011203d407b802b016e0274464832f0b0a1b6415c82a904960c341ca80ad005a20242ed8a49149629d437e870d104e034484a88830ade0e342fb40ad94d60e5453d80f31496044c53e8651015a198c53892df2129044e0148573078217dc3c481bc81e7009453586fd103e03cc538841f212903ce53d878707a6198c44490950e1a163c53a4061804e145c186851700c2009c047808901ea03dc01580b7013a00a407983910742050c58440f3804e0ae428b8061176e023c04480f501ee00ac05b8001076a03cc0e281f703d617dc5848573177210e4283865126162ebc5d686d90cc602b2079c02b004e00043938517076a01845db8787011e022407a80f7016e0f4c04e88c901e60514404816104722ebc2c286d9212a163c22b8bb1175a061438686632452222c43384831f0103ce0138517212a009c047808901ea03dc28b8061013a0cbc05d88f316122edc00083b50a2217dc09092e317710186013808f011203d407b8517005602dc1e9809d00020ed446483670f1e01840be81d501e623cc5f28b130b061c341cb86fd1046207c432881706e60b148ea833d17be1b54376814911124bc4331838517b101861b380270a2e00041da8061061a19445f892e317a501860138517011e0224015830d004e232407b80f5065e02ec1988337013a20240fa8001076a1e3c1b380b700520e54393919d0ad2209c223881d00c22fc40c78543028e0fbc1e08112831f0d9c4018be50ab6071a0a3c001004e0ed407b854307de08ec089c5f70276126c22f8bd880c3000401383b50f1e07d41ca919d104222744118865103e0d9c46480f701ea0cbc05d816117be16141b5802905c60bbc39187092612242c2a1814700c210348ad40b7804e02dc0898ba717460d9c5344113804e02740148001076a232419782cf0a4e02ec7cc8337061a1c9c38f8569071e0e1c223870507220eec0688113176e2ee45d881951611044e1b392ad17e22f94589865103c503465358a7d14ea292c328854911dd02de013809d00522324197814d059e02dc01680d10226063c26940b7804e00a446482cf00020ed40c9830d0e4e3e6405b83870e3e111c1c883bb038607941b292ad1602297c57b86510f2107965648acb14aa2b0c0cac7870329070e1b1836904f633ac6708781032b19442a48a1c829b05341b183691955053655d8365156d00ae0138517212a00ac28b8027057200041da808f119200a41b8809d083e021424d80dc8163144405840dd8a2217da029c49b010900ae0138517119200a4047837101120274016814d00a600ac5f880dd174d05360a682b881bb009c53d8bb703ea23245ca8bdf0b0a) (ReplayFast.packedGroup 6 0xb849ab868d036e061c09980c908ee12d40704099808e178437f84db09ae110c0fc83af0a2a17fc00081fb082a026408341bb88860ebc0bc85fd0376084c922816a8023110c26d85e10dfe0ebc65c805d0d9e0042141c6bf0d6a19f43dd41ef8dfe18aa0e0c4db0015027e04f81ee83170d5c28d81c0824b062c358812506ce1ae44fe428188b600043d24273a2ee45cc6a890728483069c12083070a6d06de45f81b7018109c60138aa684cb009c0008c93004e00041b1834b1561098668a91f884bb10dc21e810b0886002a0e1c1c30969096e15b828d052640a212cd0d9034e40ba080c2bb0201095e15d8af482db0aec0b6424d85760e7a046c2bb0119061e15d8186848f0aec3c941b1857606c2122c2bb0c3108f615d846084770aec11e41db8576076a0b5c2bb02d5047e15d811e81830aec060423985624eb2113c04511a600ac93d422383021d6a0cec2bb0f2a1c4c0ce421989924d5a0fac2fd005905c611f8381099e05c20f9d09525f218120f3c00106590796304824c83c30aec0f341c78ea600049e041b3a6ae498a0d1c049034506860d9850a821719cc98587ea81130224830819320ae3eec08580f31e85042e0d09063205a042c1318c8a82171fd43e39063034240b414991f100121764077918d0342098c81640898342183c0448653205a418c7dd80a382164c5c64540898326415c04483fd038d02267dd81a1205a064c82b80a320c609142499059011240ea0e3c19320ae183c8318687087e136c26a802d20be1cbc0e341a18342064e83181e1032641847dd81e51062228c086873f2089064e83181931e86078497b829b00ce1b748228fbb02e7175c0b941e183263d0c0f08d53207641842f981931e860784322802d0df2097c25141e1a05a40ec8318fbb04ae235a0c9c19320c6175c7dd88c3106e1f2407781e1117a0024822924b0e7e097481d4193a0c607cc39f819283e740ec12e903b00ae418c0f9924a83370a1c4a140a3a0c6066c81685d903ea00ac7a1800101ce3eec14984f12076028c82b81f50056066c8318001087a418432984588147418c81682930bb23d0c0f080a30e4e41120cdc1f500563d0c0739063248e415c2eb88c3106e1f247dd88bd208a1cfc81d8057033507fe280929c83eb418c0ff82191f760a4c0fa421983fe418c10c8f4304461a1c83085e3000213b481d825d16f1088e0008c2c8433000483182ef20c21a1c61641ffa0c6415c2eb81ff05de3d0c46188370f9200040738fbb117a4114393903b00ae097490841ff8002418c830868719ea00048318687185a415c2eb80e71f7620fc238803d05b21ca42878591055211e45e2903b018a09847a141f5a48e40b20f9c0ef1f7501e63648b40800b069c18387d90f921fdc153800500f2113a0f7c3d7079907962e88d66837b177c0218227037a1fd20aec60102b9078e3cc92ee839328bc1fe849e838f33e41118cf4838b13ac6a841a99f1a11ac7c441a5834a06a40d38ffe834b06948aa40938056024a0e1d2630e52166437441bd807a20d491f41a380d210d404b41a1a48e415a0cac02b012d064e41f828b052a3ee2080c1011b1d06161498f2a81233c940488f6482ff3f1c000866c82fb0fd424c402f804e00ba0a3c431034100860108146828b1dbc0a240fb8f2e03ea032c04900c9058603582ae815307cc2c880a8810700ac041415f85de46c20a3c0130765051635382de82870a7c1d5411394c6009c50440fb8e2649ca078cc6d18d6162424e83dc81d7126c64740dd920a2f72066c317212a14b42c040c58056000460980010056009c5678363267902060ff890c80ff491c191403183fe0a0a016c02d20d6421c2eb815f00fe0314842868702c211c48268cf5030a3d3c0188080818b421c016906b02863d3c06280cd206d0316843802d20d6031491f882d238201fc83a80f1235a3f0c83880131b9a10dc23440c5805a0f2c835407f805a41ac0af807f01ba421421b85ff018a4cbc81b92cd210e00b483590371c920a1c0bf40dda10e00b483585d700fe037407d8f4e81bb057c21c814480ff421c016906b0bae41c40758f4f118620dc3e487bf00b200dc7e180ef117a01fc82683f501b903ee343803120820fd40b0904c81e3421c016906b0bae03ac7a788c3106e1f243df8059006e3f0c07788bd00fe413439f80dc819b033408940eb805a05f483540cd84b2064c82040c582863d3c0af82630c5a179481b40818e7e4102018c0570bae347413085f3105a033427787f906aa3562016c02d087a00b42f1815f01e21c0437d8081018a00b40a18f4f00b203ac83a80311f85031601681431e9e178c0af825d018903ae01681431e9e3f0c077908700b2057c6fc9265078e1ed482688390ff203ac0cf89e30dae11e4195829b00be0a041a440f1805a057c31840eb87364102062c4ed208102061c59070805b3f0c0408f4f030a421c016907501023d3c0a39037007642142e982930d0e1ea42ce841901ce0652016d08502be02047a790870d0e051c81b8293005a42042358c3a805b42140408f4f028e40dc024802d04b641040338185012d00b6842868701023d3c0a39037052600ec0248c8b0d3a09c43f687f50fe241c431e86390c6e1fe442c87c710aa228c0348435209a167c10c80b50e5600b407d85a70b42131483e8441096e)) (q (ReplayFast.packedGroup 6 0x3847c9874f05fa1cbc0b08c7a81c3139c064c1bf1e46082a05fd3031a35029623a83428133009c5664081886e13ea036c7010df6060a032c25b056e40d4142904a80b7119c39e853504fe3602027c04f001b003400281ed00b501761e484b480b700340008511000a131426a843f087a016c33680010a2210f421f86a5248e0fb202dc05b0572000415486a5248e3d4202dc8e905e20192006c00500b600341a7849e80b70034002805b0896079a02dc00d000a016c90181e680b71354262804f087e040c3b5853d0ec61dc49738517000a08f4123930b0cf600743b8802704a602fa027c00d000a08dc0e3400d8a2a144c2888ea2800b13540d8843109ba131402e84db00da00148c1917f001a068c7d2400d809e4374133804f21ba177480d803b20f6069c183844f0c821fd400687c70e650016218804f00ba00140d981b10b4a2d345dd4005886206c426e806d098a017402784db09d6068c02d800520463ce413380c8800b136c02e806d0862137427581a3009e13140d8805b000a3d347d9830701fe1a5426083bc800b001404081050399001600281ab210501960a7933e800b1a5407f80050e49016e29c8fd521ca40d47b290e9034e03fc34a84b710c6216c42e87d90f9222544228871077a026486b805b00ca429a04cc0a50a461a6422685530a9e1684356849b0c250206813802d034e082a036c4c500ba10c402784db203e43848c3917d0d2a13740d8907f230a03fc03684eb096e218c3fb840680db03fc1f3804f21c200ec10685a50366442c7b58fab00ae113c3f68859058e1e848e59127014a148499f917480cb02d413f933e80bb10c402784db098a137426a81b1010201b40e38119076248343cc806500ba169428f816523160ec40e3920d0f32098468a818f036a026439a872f029600b424385d901fe03844928849270906d60da8f6b03ba03bc50741dd9ec23eb416d8f4a80bb0ec41308d1509d6063c02e814b036a3d840e6c0ef144d052e04c872f05f23f5a02ec3b12316063c1308d1500ba026439a872f005a121c07f80e1204a0c6c79d40e1805a03fc2ec86830526069c077814b1b6603847288f7b27723e8202ec3b10d0606d402e829323ce03a411583610fda169c42c8273096612dc29080ff267e411a0dacf35203a3ef4208902080cb10c403285050365046621881b1009e06d428181a3177600047a884cd023230920dac4310362013c2d281b3028f3d445dd406d886213fc0a3806d01b608240d9c3190b5a0f3a036c43109fe06c40da84d5028e131403682be829f4d5c6eb814f0a7501b62d2849500da06cc2b341b5a7a6051a0c7c26119f1061e1438360810306c426a84dd098a10c402784db036a02047e881a31776099c799408189b610c402784c509ba13540d881b50d0e18840c782590416061c627804900d20204479824d00c9063e26d8431009e131426e84d5036206d40c781cd03463e8a0e6c29309b610c402784c509ba13540d881b5031e1a1c0e681a31f4d07363ea88a703461fdc4588f48836b436c80c907922f646041498240836310c42f185ff039a18bc009850326e5061e7e88f5f21b603bc3438cf50002289a01cc1b50cdd00ce01c80331e55058692388fa8297052c4a1415fa3c61b6c137413f8bc207ba03cc73f00f9002607785d9043646343fa8009237101864628a7d06ce2ee2018c061119201e45ca815f001610f401840798c020184346807911921a2c14581610c5e17842f181870dde3e7406092430406365c09f884711fd061e975851e82c3097403080010a224bfc114407980c200a2037c43d00150186346868b0c3e0a7c000841502a2188c03087ad00021054060855100de0a2c1e284b5031501be060828b030e193446782c880c30a2c000868d0d16188c14f84150c3e03042a882a300c201bc37f807906620c84207831e80f3189c000868d0d160a7c20a80c10546018464688eb0c9601e492384710ed901be4ff8475030e077404e40618546000420a861f0c461a2c346829f0182154414582b900c227fc23a81871241018631380010546187c311868b0d1a0a7c060828b00de018418a88e10512144c9e0406f8e7e058415c868d0a12042c122806f00d9018637f80610c3e05840008627082a0b4c19888eb0362192c92e847327810a8e3458001082a0a7c0a882a30572045431383910516138c30f86230d1a03042a88513054e031e31a80c6854f083c4898a2c85471b243458001082a054434680c10c460e24923929701610a7e345876903c10a561dc870285170a2c28b828d851a0f04294428d9af60a2e2bc83eb0051084e009801d107a17b2105cb530416146452c420b84162d9428b8b52824f049c0f0420b86d22c320fac72f0b8505ee3d1817a83773ce479282911e5506de000841508fd060e0608551048d04c629091ca820f158c0988183041614cc3654031a5d600c428f40e18d521f0415140c99faa3f04813918b2036113c3fa87d70fda2164183848f239615248e840998cca314450386771475017617d81f48023135c65c844309b61bfc2f081f9075e017428a8011013217f4000816b019249143358bbb19ee0d4c64c40c986fe0ae423b835b2781026622186ff0dce178400886d309b60ebc28a84c703f2141465c805d0bfa19c400081fb09be135c0dd8099063a) (ReplayFast.packedGroup 6 0x8e4252801e820b02ec00f40ed872205c402a8143240209b48d540e38a22145406ac0010135034628a8030817f00a4464869101d902b606a827b015901ee10f80270586007e10f86830c06007c03d8105057214542d685e30002083c9858505022901ee000801f043e14ac1a28c1d0d06180c05092f90ae20b4415c884102b6092c1078495197a115406185c9045a3d5200fc52b037e087c0138415068a02fc0aa92bd0ce633dc03d8013003e108c0718f3f092214242d2845502a6100c005407b804e4af4339807b002e00940fd812b06e20b440f284cb23aa034203dc027257a01ec3398d17018604dc28281c9092e075c26585c508ee4cac78b85430542485a0e4c5a5085a181c97c4155837e087c01380bf0a560d141b28bc3044a2eec28281550bea169400592f9060a02820aac07b174a4c2c4748b8708a62f049678b7880f7055403d8f9d0b8202840e0c5a5021502fe05f836507c9008e3288022837f145410f4191886e06420ddc1ff0c1506e61b78367068d06de00f8503085900be985802e8363009c0d88049043d016e65e81b700b633ca0dbc513004e3a8a02dc05b242d06462ff8e7b032106d62f58325164906ce5bf865117d5045e06c81168363009c18541ab8e4e3d420d0c1d506620c8c1ef419d8a2e00a206bc0d715ad066e00e80150125064e0428bac830f0994041403f807e061a008c4db05ae004437f81930c6100460c981f90c0200420c9c4370dfe1444181822926160974160418d8a32069a0b6c6e524d504d630087a30061004600881c0801b0ff400640d7957a09e455c406b826a1c5402a402f849e01ac01740bf817e28ca06aca55059a292a041c2c3176a020c2888bc48107020c5888be701aa4cdc5f740d597ce020c5888027271e485c2a38be30d820ed2041cbd10bf215dc06a80831789035610081d701aa035c2b581b882b7004c00e82490bd9041e27b810709d1056652d810a827b13e41498692827705c4110805480bf307c02f84af1519017e28a805e825f0684398405f804e1464102402d805a0bf402f41298a2e021a087c10f0aea2dea087c381170a2dfc0f8854306ea221c4148b9116ed02960528028820b4ddc945852b02a6087a055c72f015503b610986ea812b1794923809481bf041498240c38ce606da05ec5d9033502ee313816c811b075c0464021803e008205bc2cf016d027e10b8128811b072c046409980521704464405f85d60bfc815402d805a0ba402f405b817a02ec013805b0e26026465e8359069a3a8c6348c9901861eea02dc05b0afe2d4a02dc591038e02ec02d844b0a8602f40c6876b01da036c04f845f09c2037a02dc5430b22071c05e80bb01b6027c2c989bf00b5027e8e2876b0f3d016e0008cf5031a102c0e3825708be1174245810f01be169467780ed02b21c1464c805b0dbe1b846298867013d043e12b815b01bf080411d8a44817702f42c881c70a860ec405d87130ce62ff48fc845d082a1aec0ce81928177164405e854319f2152c10581c7082a0ec4087804f01be063433980bb082a043c02780df0b4a002c0c68c4f258222940d38c99069a32f206fc673025e04f406f84910a120454212845f0ad502ee05d8496822b0f3c2d2800a821f063433984230976319429d87690ebe117c087856b084215442a08005108d02f64aa8cf10b22151c10580bd0762071c5dd8795241a32f433989bf024e0d9467b40bd804e0a32043c1ab176e021c2c880bd074a2fc40e88b12817b2e0c08a8591017a2fb404381b10a8604ec5e992d706f906c62c880bd06be2fb40438b1303e206c44438596836320a46b08bb6822b2f4c0438b13174e2e0c1d080bd17da15d45db8807104e20745e383fd022a18cc1be4115810e16445f2813b1006111c23740bd97a600045088877000228440438b13170602f45db82b904464b745f2408792a6021c5f68001142212745e98bc717b24cc433981b117e215ec3ca856505720e7434f816b0c4a04520d8c08717da0004508849d17b22f4c5db81fd170609dc41382a511062f942a28374810f1a0c161800117da126c5e3808717b106ae5f48511178d045608a82f1085e1252043c201010d069e56681958a2e42520c9c29d0ac9063e180816900c906160df820a812306ec0488293051e3e420c1c2fb05ea064a0b6c2ef05c905860b684268273112c06240f38cea19c433986552491021e015922c80cf4bb49a8868e80931b942f6402f94b6094424b401b887e01241728049087e4c74024843f013600bc21f80490926006c0e480a125f214aa024c43f00ce144c01384d500924b143b087771191019e062802f887e491c0178403009d00be26280490812058422a84570196068c24280870ee21d8c339802f0a2a4b6c04d402f81e6012404b806708520f9409c802e82c301242d58096829f0314517414b89ba02220a2c14502d504fe07480272785046629881050cf24392082c291097d02062ff80808127024c04b40e9808e3254033819481c30874253826308fa038430080cb020a178407482fb05ce02247be86a30626465c19985c90e3a05ac09f410584c60874253847d01c23e4c17e80e99f0a3e440c2872c81c303a426a80e081d303a430083fd03f103a67c982fd1e563e442ee829323ce1fcc3f88891114607d47c6846b01d23e22070cf911f1a))) (q (q (ReplayFast.packedGroup 6 0xfc79582b9053605cc7b882370a5e2d540988f8a807f17fc21b937b085a07147c5403b9f223e140038f570bca3e24795865b1b9a3e1c23c81908037001c9238f56800f001c03a80e10036058c7c2401b9f22001c0088f930036137426a80c880373cac14985d90076087426e808911620c1c3fa87a900f206a2003c007043a01647958f910146000a003c003043a3dc400d8f8500863e44003868700ed006e7c88f7100061a1c03d84df003600fc044407b80063dc410e861d0d0e3e4c2e9863d0cae229c3fb88b10295006e00d856d060e052a03cc09104ea3caa03ac0111f2501c60008415024d01a627c813d0d8d015e0008b7d021e2dec5bc82b908ee10c4985404d8a2205fa025c5170d410116004884e8083011400480270082491c94b804a808f0024355404580121f6c026800901f2080497380470002015c3d683c30486011419c833f06ee1dc4308405780124b9c18483f3008a0ce2023c00925ce040c02383090cfe03e410083c900ae0dec03c833880af002433f80f903d2082401380010722087402b854305720ab427180c70682165c90b887d100a016c1ad826b052e19440c3405b804e031c000874907b209941a880ea80af009c92384770b0101360e786aa808f002415c92e7022d00de604849b180d00ae1f8802b00124b9c01380010d56017c0c582ad061a080446c852d07e605c41e488c1006e145c04486870d7a2a12015c02b07e200240138041008e012e8d18445154d011e00486ab04021f6c973804507e6090c8fb404580121aac100810325ce009c01488e1212a1d843b491df00f1010600492e7004e02941848339009900ae15c800925ce009c06c80f9040201040158b3d008a1cfc04c80a50d5e190a022cb3d0012040c93386428057010400480d901f2080400492e7004e2a9c294807b08ea0fcc46c852d0e7e0b1446081410055010600483f1004e11140208045006e145c02388c900124b9c0138001067e161c3b8861124c601c2023c009109a03649738215004e00048d18c8d076a17dc84a849b0d0e11dc7c8854304d2485c5d68087025e1be42f3915e808b145c0208045062200241f8844501b203e4100810325ce009c45c873f2346003c09d4045808200241f8844501b203e4100884d02064b9c10a80270002011c025822d0642145c022873f2346323409d82cf076a06d405680cd093604bc0c440478a2e010400483f1088a0854022873f0562468c004884d004e000406c80f9040202b41da810325ce04ec0078f99036a0334168849b08360622022c00901b203e410092e7004e232404c833f077208fa020c0270339003e007833c807b0a5436193328057035c52b40238d0e1ff2004c02b004e010403480b9012601140118009007a0c9c1c8805a8013008c00486c9007b009c18b4023808e11dc26b802705de00ac020804708e211dc9d780690126011405c800910a200f400087032622157c28183a90b4a008c21485550c21008e000808317862f245bc8bc100462ea2020c2ef007a0024020802701ea00ac9d9803d00121b1435b87310189011e26d81a3001200f417780418c3604e201ec513001100d6013830c801300ac013821e8007000c00d9141007a42e408c872d0006006c8a08009007a060c85c4009807a000c85c80970119000e8ad803d00124d140208f8f007a42e42ec80351ffe037c077800319161ea48a54009808e3e3c0048fff00ae445c29f82bc80af00248e14047807a42e48ad80472282038402b40598e7e4d12023c03d0232456c3418f8f007a42e4023914b1ffe03bc001934507ea445c45e931f0179011e01e90b922b61a0c7c7863b08fa279a001d0b922b61764004808d141e000c2359342807b491c8ad91410012032c2eb8041008e3ffc02c86830142359c41888a323c6445c15c873f03c61914903801f017e07cc8ae808b08e2058401e405980120b0a020d1410082445c39f8f8f0bae43fc22880d31ffd01062eb8f8f118620dc3e4809c807b022402c803d22a20fc40204059a172046476d40418986047423b81a5030900f602c803d1f1e006c8a091d31066224441687f90082011c07f869500120bfc6a085c70b2a05941aa80e921fe278c200914480b317548ad403da48e03fc8a081691a8100267ff803700363e3c01e90b90232456c004803d006e006c23e403da48e00de013803d006e3e3c015876c806f00dc8ad4057a172037c9664037a2823ffc01b923f106e1f242eb807501ce22f488b873f21fe1144729403da282039c02c90ff007a3e3c02b915b08a2492a01ecfff00b245048ad803d217210a446b403d805611dc8ad91411ffe00f407b847100b243fc0138047017204040cd91450a6648fc4168839033e11e45aa81d903610166238915b2282009c02c8f8f044e03a485c817d03061cb202cd1410bae230c41b87c900ea01642669117013b22f47ff4059a2823e3c073914500b2492c2288f8f228200dc91f88370f923ffc23888bd07ea445a04bc21d02ee089c214408da172456c2ec81191ffe023488b841d037a3e3c00d9140811b3ffc85c915b1916176408c803b0f52452c26e84d924c6193c05a82192561018e06a817702f204fc02380010c8a18fc903809703a616bc03183e900020274046881b06410416082851b01a90416295812b020a0fa406a412b820a) (ReplayFast.packedGroup 6 0x4140134005800e01ba000c003000e18040798019000a000c00b86250c4e22140008011064605fc3ce85070182047c19986f0802f071c027860100021db410380168033000c0c540058006491c0028d530bca002c079802b009a4a2a002d247000a002c0dd8445248e001400580f30826071a002c0070007001400189110032005400e80af016608cc8d685ad003604cc0cd401b8212491c005801b04a5006600280031222118c00c9247249211942db85af0e3608cc1b680b1002609540128011005600bc190833302d500be020855d01f61b42012c5b70b5e08cc00992470162094c084801b90820102001c00d020a19cc00c8005248e002c010801b014234549e984a50aca0ae4109930b049610b427b84fb23aa326c1878025005e000c1949094800724c41e4857d03be000a017d30b049613ec2828044804b4c2c010824b09f6491c05b8231045e16bc00a8467008a1f9c0cb809f1055006e015801a8033001492386590e52003408282a90015001600c8005004a19641fa800d028d00960028019004a00341f68bba804b001400c83ed108600d2002c0190002009405a86590ef6498c394800d000a17fc0058051022a008416a91d4804b0004008830100d201940c782ff004a00345dd874b04c6042c00284f7059604449548814804b1a2c000818f096a00bc0688511003e009401f83c8805f06340e34019820a110c082800d0cb2041400680e3006a04b400c84a5008100ae30091ad0bca00540214029805617dc24e803a800f038c0bf4003800e000c8ac80890822453a013c04f0015009603885648037006c04a4021a34600ba00bc17b0015003628c825d001a4f4c01c86730d1e1df468a80a10aca16ec00b802105324c4405685f701da009c258859710fa1c4401240278372485a012c027005200943f1402999c20da45d84025804a00aa013c02b15862b2c012c181035e0c32010c5bb2129005e00b86730b7600840619094802f028433985bb0042005c01280270b66002c154835b0dd600a2000c4dd008e0974313803d0a22136423b8000808f011c1fc84dd00161364289804b08ee042c0e3404789ba00f426c81ac807b0fe426e816f02ea002c30080470706042c0ac825d01ca045403991a304221bbc8ea803d0289011e26e84d90a32145423b81c68003000409240458002041a021c5cf00d901060008228807f173c047403d8b9e109a01cc001015100de2e7811a806b0004352402b80020e9a013c0010f65008e2e78150801f173c2a84009858600060048001086e08dc0228517001e00aa000c001008a009c0118acf007e00d2011c0450002002431880230566012c02140238012000431886fb004609c201ac0012679003e01380010bee014c1da4009808a003c01a8bcf006e24540078009008a00d4587800101062ecc9c58037004e29dc0f592e303662fac3ae8be1001a19aa01bc00f008a2f0c01ac0090002003c022803517764cf401c8ba90572485c96e8166806b003c004804500ae00d4342803725c6082a01bc00f008a002402b8685075a4b8c5d54035808a003c00480370002020c24d82b9006a2f2c48b8bac806b1e349859235086200d424a84472616102c0fb92dd08ee150c90b859701ba2c245d8887f10f60524432886909ea1d5c4394037801e0024022802701ce044c52581a7006e0ae453592dd075a490490b4039801e002456940378002020c0138a71093629da015c0010106009c04385f7093600ac538403597560d9c09440098012080407c800f008a000406d8bcb25fe4cf2007c00f0402011a007c045000200f4007805f006a468c017819906a200da01ac035001e00240c5852d008200e402c8170808300d400782b9031614b401e824b00820f2403188d9059e075403e87550ebe155a01ac035001f00f4004800f0072010439f83ec8073000c1348006801f00f410b8045001e00e4372805b00aa01ac38182830571016e004852d047e016697388d88073009c06391a3005e016402d400f80720e4400480270052232405692e70742003c167814c807b00240138f510082114401e830d0052232405685870742053201cc045004e000418680390bee0ed405681430242018201ec0091ea201042288027007a01540a1817106c60d442c381230e6e3002031c009000206aa021c0270002010c2258ace80b30d8c1a5802707c60992021c00101ce10ac225803f86c6304a01dc0850fc100ae1b38192804700241bc401b8036002404d401b9aa6018c28a814f00120e4c1a740078046006c0038f57002211b43d64023800e3d5c9238f8500363df40038f5700461f34999808905e63e4a011cf850006006c7be80071eae0b8c0119231014e3e4a011cf911f0a000c2e680071eae02240ab92af105a20c4795802b2376228c0af8f710e7e3da42288022806705b40ae401b800e3d5c187801b00063e440198f8502ae48fc41888a31e5604347b8873f1ed2097c01140338066001c11a8f5680670224019801b1f220b8c0038f5706223e4c00186f90076173404484d5098a3e347c580ab1e5500ee001868701123e140ab931b0b46033a00dc01100363e147c9808923a620b48e0803b000e3d5c7958f911f0a3e4c8e9882d10b217941198013007e0ae414d81731ee21d9c7c88f851f26474c4168859000e3d5c2f282330026)) (q (ReplayFast.packedGroup 3 0x17414040078c3e188c0f0800f0df6008c0088071000e02ec0028003000200643b2803305520bb423880470502005400e91ad076e467c0e181350341006637d8799000209142384017805a03c2003c54d000b1e64000920d0176188c30f867300e2078401f800f000a11c40058455021600843b2808107e5001626287990002483400886230c3e19cc038804703c200fc007851b12561014281845508ae07043b28049006e125c0db81db00fe0d0a001c5150a26087a000c003032a0002001c51900031db40008007070614540e34001800200340018c248003000c0008d15014205fc1df82b88003000c0008005000f) (q (ReplayFast.packedGroup 2 0x2ec311861f000a1e64000807100221bec0f08023001e001c00584dd000608d400a807e8007000c05d800b0c46137430f800f0df600443cc8001002600563b282451255004e03f8016800f1bec01181e100e202ec311861f000a1e6400380130552005409a83290061004e033827d00261b8a00ac003248e) (ReplayFast.packedGroup 0 0x12000428880010a32000400685170051000600f80fd0d16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30333 : (runProg 6 (evenMask 217) (s30333,get4 s30333 0) p30333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h40 h70 h84 h86 h88 h96 h104 h106 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R (R Z6990 u70 70) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4749,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z1753 106),(R (R Z5341 u86 86) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2624 113),Z6172,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3761,Z7169,(R Z165 u36 36)⟩,⟨Z1075,(R Z4939 u86 86),Z1075,Z1075⟩,⟨(R u40 Z1983 40),Z5579,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2855,Z6346,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z421 1),Z4068,(R Z7351 u118 118),(R u1 Z421 1)⟩,⟨Z1305,Z5056,Z1305,Z1305⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5765 u36 36),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3114 108),(R Z6667 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4322,Z7841,(R u15 Z622 15)⟩,⟨Z1490,(R (R Z5205 u84 84) u86 86),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6013,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),Z6814,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7033 u70 70),(R u65 Z26 65)⟩,⟨Z876,(R (R Z4850 u38 38) u96 96),Z876,Z876⟩,⟨Z1808,(R (R Z5371 u86 86) u96 96),Z1808,Z1808⟩,⟨Z2679,Z6210,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z195 1),Z3811,Z7196,(R u1 Z195 1)⟩,⟨Z1145,Z4977,Z1145,Z1145⟩,⟨(R u40 Z2050 40),Z5648,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2946 113),Z6496,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z482 u42 42),Z4140,Z7452,(R Z482 u42 42)⟩,⟨(R Z1337 u92 92),(R (R Z5079 u38 38) u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2295,(R Z5793 u38 38),Z2295,Z2295⟩,⟨Z3175,(R Z6712 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z682,Z4438,Z682,Z682⟩,⟨Z1508,(R Z5246 u84 84),Z1508,Z1508⟩,⟨(R u49 Z2514 49),(R Z6042 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z6862,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7067,(R u1 Z44 1)⟩,⟨Z936,(R Z4875 u38 38),Z936,Z936⟩,⟨Z1860,(R Z5393 u86 86),Z1860,Z1860⟩,⟨(R u49 Z2713 49),Z6242,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3849,Z7249,(R Z270 u38 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5004 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2135,(R (R Z5713 u36 36) u96 96),Z2135,Z2135⟩,⟨(R u106 Z3003 106),Z6548,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4210 u84 84) u96 96),Z7694,(R u106 Z505 106)⟩,⟨Z1393,Z5134,Z1393,Z1393⟩,⟨Z2347,Z5857,Z2347,Z2347⟩,⟨Z3210,Z6735,Z3210,Z3210⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4556 u36 36) u38 38),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1545,(R (R Z5272 u36 36) u84 84),Z1545,Z1545⟩,⟨(R u113 Z2535 113),(R Z6090 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R Z6899 u70 70) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z113,Z3704,Z7125,Z113⟩,⟨Z980,Z4920,Z980,Z980⟩,⟨Z1918,(R (R Z5532 u36 36) u96 96),Z1918,Z1918⟩,⟨(R u63 Z2811 63),(R Z6288 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3982 u84 84),(R Z7288 u118 118),(R u79 Z343 79)⟩,⟨Z1287,(R Z5026 u38 38),Z1287,Z1287⟩,⟨(R u106 Z2179 106),(R Z5745 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),Z6592,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4270 u86 86) u96 96),(R Z7739 u118 118),(R u79 Z557 79)⟩,⟨(R u28 Z1410 28),(R Z5160 u38 38),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u106 Z2380 106),Z5957,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3249 127),Z6760,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4646,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5303 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6128,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,(R Z6924 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R (R Z6999 u70 70) u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R (R Z4768 u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1761,(R Z5348 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2635 113),Z6183,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z174,Z3765,Z7173,Z174⟩,⟨Z1084,(R Z4947 u86 86),Z1084,Z1084⟩,⟨Z2003,(R Z5587 u96 96),Z2003,Z2003⟩,⟨(R Z2881 u24 24),Z6410,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4080 u96 96),Z7392,(R u65 Z434 65)⟩,⟨Z1319,(R (R Z5062 u84 84) u96 96),Z1319,Z1319⟩,⟨(R u108 Z2275 108),(R Z5775 u36 36),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3128 63),Z6691,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4354,(R Z7852 u118 118),(R u79 Z646 79)⟩,⟨Z1495,(R Z5222 u84 84),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),Z6831,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7038,(R u65 Z30 65)⟩,⟨Z888,(R Z4860 u36 36),Z888,Z888⟩,⟨Z1813,(R (R Z5377 u36 36) u86 86),Z1813,Z1813⟩,⟨Z2694,Z6219,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z211 1),Z3820,Z7201,(R u1 Z211 1)⟩,⟨(R u88 Z1156 88),(R Z4982 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z5659 u96 96),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u113 Z2958 113),Z6520,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z486,(R Z4156 u38 38),(R Z7486 u118 118),Z486⟩,⟨Z1341,(R Z5087 u86 86),Z1341,Z1341⟩,⟨Z2304,(R Z5805 u38 38),Z2304,Z2304⟩,⟨Z3188,(R Z6716 u70 70),Z3188,Z3188⟩⟩,⟨⟨Z690,Z4466,Z690,Z690⟩,⟨Z1512,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1512,Z1512⟩,⟨(R u49 Z2520 49),(R Z6058 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3324,Z6878,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,Z7079,(R u65 Z65 65)⟩,⟨Z960,Z4891,Z960,Z960⟩,⟨Z1885,(R Z5417 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2739 113),Z6254,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3868,Z7257,Z300⟩,⟨Z1242,(R Z5010 u96 96),Z1242,Z1242⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5717 u38 38) u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3007 106),Z6560,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4216 u36 36) u84 84),Z7704,(R u15 Z519 15)⟩,⟨(R u28 Z1398 28),(R (R Z5139 u38 38) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2358,Z5868,Z2358,Z2358⟩,⟨(R Z3225 u118 118),Z6742,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4588 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5276 u36 36) u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2540 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z6906 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7134,(R u65 Z118 65)⟩,⟨(R u28 Z990 28),(R Z4925 u84 84),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1923,(R (R Z5542 u36 36) u38 38),Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z6300,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,(R Z4009 u36 36),(R Z7292 u118 118),Z354⟩,⟨(R u28 Z1291 28),Z5034,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u106 Z2187 106),(R Z5751 u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3057 127),Z6600,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4282 u86 86),Z7767,(R u28 Z579 28)⟩,⟨(R u28 Z1414 28),Z5166,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u106 Z2385 106),Z5963,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3253 127),Z6768,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z6140,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3465,(R Z6936 u70 70),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,(R Z7008 u70 70),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4782 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1785,(R (R Z5354 u38 38) u86 86),Z1785,Z1785⟩,⟨Z2665,Z6192,Z2665,Z2665⟩⟩,⟨⟨Z185,Z3774,Z7180,Z185⟩,⟨Z1094,(R Z4951 u86 86),Z1094,Z1094⟩,⟨(R Z2024 u104 104),(R Z5604 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z6420,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z4106,Z7420,(R u65 Z446 65)⟩,⟨Z1323,(R Z5070 u84 84),Z1323,Z1323⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5781 u36 36),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3152 127),Z6699,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4380 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R Z5233 u84 84),Z1500,Z1500⟩,⟨Z2454,Z6028,Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R Z6837 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7049,(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4865 u36 36),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u108 Z1846 108),(R (R Z5381 u36 36) u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2698 u84 84),(R Z6226 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R Z7225 u118 118),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z4988,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2099,(R Z5671 u36 36),Z2099,Z2099⟩,⟨(R Z2989 u42 42),(R Z6527 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z496,Z4176,Z7594,Z496⟩,⟨Z1381,Z5111,Z1381,Z1381⟩,⟨Z2329,(R Z5812 u38 38),Z2329,Z2329⟩,⟨Z3195,(R Z6723 u70 70),Z3195,Z3195⟩⟩,⟨⟨Z707,Z4506,Z707,Z707⟩,⟨Z1516,(R (R Z5263 u84 84) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2527 113),(R Z6068 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3342,Z6882,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3691,Z7103,(R Z87 u70 70)⟩,⟨(R Z965 u84 84),Z4908,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1896 u38 38),(R Z5462 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2768,Z6262,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z318 15),Z3876,(R Z7263 u118 118),(R u15 Z318 15)⟩,⟨Z1264,(R Z5017 u36 36),Z1264,Z1264⟩,⟨(R u106 Z2171 106),(R (R Z5722 u38 38) u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3011 106),Z6566,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4242 u84 84),Z7720,(R u79 Z539 79)⟩,⟨(R u28 Z1402 28),(R Z5147 u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2372 u38 38),Z5891,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3229 u118 118),Z6748,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4608 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5282 u38 38) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6100 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,(R Z6911 u70 70),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,Z7144,(R u65 Z129 65)⟩,⟨Z1048,(R Z4929 u84 84),Z1048,Z1048⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5549 u36 36),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),Z6316,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u40 Z368 40),Z4034,Z7304,(R u40 Z368 40)⟩,⟨Z1297,Z5044,Z1297,Z1297⟩,⟨(R Z2210 u44 44),(R (R Z5756 u36 36) u38 38),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3068,Z6620,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z600 108),(R Z4298 u86 86),(R Z7794 u118 118),(R u108 Z600 108)⟩,⟨Z1465,(R (R Z5194 u84 84) u86 86),Z1465,Z1465⟩,⟨Z2389,Z5980,Z2389,Z2389⟩,⟨(R u127 Z3257 127),Z6782,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4718,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,(R Z5312 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6159,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R Z6945 u70 70),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7024 u70 70),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4797 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1789 u36 36),(R (R (R Z5363 u36 36) u86 86) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),Z6198,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z191 u84 84),Z3799,Z7189,(R Z191 u84 84)⟩,⟨(R Z1100 u24 24),(R Z4969 u36 36),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2029,(R (R Z5608 u36 36) u38 38),Z2029,Z2029⟩,⟨(R u49 Z2926 49),(R Z6443 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4126 u86 86),(R Z7442 u118 118),(R u65 Z452 65)⟩,⟨Z1333,(R Z5075 u86 86),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5785 u36 36),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3163 127),Z6707,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z4420,Z669,Z669⟩,⟨Z1504,(R Z5239 u84 84),Z1504,Z1504⟩,⟨(R u108 Z2492 108),(R Z6035 u70 70),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3295 127),Z6852,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7053,(R u1 Z40 1)⟩,⟨Z917,(R Z4871 u38 38),Z917,Z917⟩,⟨(R u108 Z1853 108),(R (R Z5386 u38 38) u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2705 49),Z6231,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z250,Z3842,Z7245,Z250⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4992 u36 36),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2108 u42 42),Z5704,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2995,Z6536,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4189 u84 84) u86 86),Z7629,(R u106 Z500 106)⟩,⟨(R Z1388 u92 92),Z5125,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2342,Z5826,Z2342,Z2342⟩,⟨Z3199,(R (R Z6729 u70 70) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R Z719 u70 70),(R Z4522 u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1520,(R (R Z5267 u84 84) u96 96),Z1520,Z1520⟩,⟨(R u113 Z2531 113),(R Z6079 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R Z6886 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,Z7119,(R u1 Z92 1)⟩,⟨Z973,(R Z4912 u38 38),Z973,Z973⟩,⟨Z1905,Z5519,Z1905,Z1905⟩,⟨(R Z2777 u38 38),Z6278,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3882,Z7279,(R u79 Z334 79)⟩,⟨Z1282,(R Z5021 u38 38),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5728 u96 96),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3024 63),Z6579,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4258 u86 86),Z7729,(R u79 Z550 79)⟩,⟨(R u28 Z1406 28),(R Z5153 u36 36),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2376,Z5942,Z2376,Z2376⟩,⟨(R u63 Z3238 63),Z6754,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4620 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5290 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6108,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R Z6917 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z158,Z3756,Z7160,Z158⟩,⟨(R Z1070 u86 86),(R Z4934 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R Z5557 u38 38),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6340,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4054 u84 84),Z7331,(R (R Z401 u70 70) u104 104)⟩,⟨(R u28 Z1301 28),Z5050,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u108 Z2223 108),(R (R Z5760 u36 36) u38 38),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u28 Z3086 28),Z6659,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4307 u86 86),(R Z7815 u118 118),(R u108 Z609 108)⟩,⟨Z1479,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1479,Z1479⟩,⟨(R u106 Z2393 106),Z5996,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3261 127),(R Z6791 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4735 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5330 u36 36) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2610 49),Z6166,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z6983 u70 70),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R Z6991 u70 70),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z4750,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z1755 106),(R (R Z5342 u36 36) u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2632 113),Z6174,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3762,(R Z7170 u118 118),(R Z166 u36 36)⟩,⟨Z1081,(R (R Z4941 u86 86) u96 96),Z1081,Z1081⟩,⟨(R u40 Z1984 40),Z5582,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2859,Z6347,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z424 1),Z4070,Z7359,(R u1 Z424 1)⟩,⟨Z1306,(R (R Z5057 u84 84) u86 86),Z1306,Z1306⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5766 u36 36),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3119 u92 92),(R Z6668 u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4326 u96 96),(R Z7842 u118 118),(R u15 Z630 15)⟩,⟨Z1491,(R (R Z5206 u84 84) u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6016,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),Z6817,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R (R Z7034 u70 70) u118 118),(R u65 Z27 65)⟩,⟨Z877,(R Z4855 u96 96),Z877,Z877⟩,⟨Z1809,(R (R Z5372 u86 86) u96 96),Z1809,Z1809⟩,⟨Z2684,Z6211,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z200 1),Z3813,Z7198,(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),Z4978,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5653 u36 36) u96 96),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u113 Z2947 113),Z6500,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4142,Z7458,(R Z483 u42 42)⟩,⟨(R Z1338 u92 92),(R Z5083 u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2300,(R Z5794 u38 38),Z2300,Z2300⟩,⟨Z3177,(R Z6713 u70 70),Z3177,Z3177⟩⟩,⟨⟨Z686,Z4450,Z686,Z686⟩,⟨Z1509,(R (R Z5247 u84 84) u96 96),Z1509,Z1509⟩,⟨(R u49 Z2515 49),(R Z6044 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z6870,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,Z7069,(R u1 Z45 1)⟩,⟨Z939,Z4877,Z939,Z939⟩,⟨(R u108 Z1864 108),(R Z5403 u86 86),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2719 49),Z6244,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3854,Z7254,(R Z271 u38 38)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5007 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5714 u36 36) u96 96),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3004,Z6555,Z3004,Z3004⟩⟩,⟨⟨Z506,(R (R Z4212 u84 84) u96 96),(R Z7695 u118 118),Z506⟩,⟨(R u28 Z1395 28),Z5136,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2348,Z5858,Z2348,Z2348⟩,⟨Z3213,Z6737,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z726 15),(R Z4574 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5273 u36 36) u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6091 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R Z6900 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R Z7126 u118 118),(R u65 Z115 65)⟩,⟨(R u28 Z984 28),(R (R Z4921 u84 84) u86 86),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1919,(R (R Z5533 u38 38) u96 96),Z1919,Z1919⟩,⟨(R u63 Z2814 63),Z6290,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3986 u86 86),Z7289,(R u79 Z344 79)⟩,⟨Z1288,(R Z5027 u38 38),Z1288,Z1288⟩,⟨(R u106 Z2180 106),(R Z5746 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3050 127),(R Z6595 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z562,(R (R Z4274 u36 36) u86 86),(R Z7746 u118 118),Z562⟩,⟨(R u28 Z1411 28),(R Z5161 u38 38),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u106 Z2381 106),Z5959,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3250 127),Z6761,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4678,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6131,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,(R Z6929 u70 70),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R Z7001 u70 70),(R u1 Z9 1)⟩,⟨(R Z810 u96 96),(R (R Z4773 u84 84) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1765,(R Z5350 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z6184,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z176,Z3769,Z7177,Z176⟩,⟨Z1085,(R Z4948 u86 86),Z1085,Z1085⟩,⟨Z2015,(R (R Z5598 u36 36) u96 96),Z2015,Z2015⟩,⟨(R u88 Z2892 88),Z6411,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4086 u38 38),(R Z7393 u118 118),(R u65 Z437 65)⟩,⟨Z1320,(R (R Z5063 u36 36) u84 84),Z1320,Z1320⟩,⟨(R u108 Z2276 108),(R Z5776 u36 36),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3138 63),Z6692,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4366,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,(R (R Z5224 u84 84) u96 96),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),Z6833,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7040,(R u65 Z32 65)⟩,⟨Z889,(R Z4862 u36 36),Z889,Z889⟩,⟨Z1814,(R (R Z5378 u36 36) u86 86),Z1814,Z1814⟩,⟨(R Z2695 u84 84),Z6220,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,Z7216,(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z4983,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5661 u96 96),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z2965,Z6523,Z2965,Z2965⟩⟩,⟨⟨Z488,Z4160,Z7487,Z488⟩,⟨(R u28 Z1343 28),Z5103,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2312,(R Z5807 u38 38),Z2312,Z2312⟩,⟨Z3191,(R Z6720 u70 70),Z3191,Z3191⟩⟩,⟨⟨Z691,(R Z4470 u96 96),Z691,Z691⟩,⟨Z1513,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1513,Z1513⟩,⟨(R u49 Z2524 49),(R Z6062 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R Z6879 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,(R Z7080 u118 118),(R u65 Z69 65)⟩,⟨Z961,(R Z4904 u84 84),Z961,Z961⟩,⟨(R Z1892 u38 38),Z5429,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),Z6255,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,Z7259,(R u15 Z308 15)⟩,⟨Z1259,(R Z5011 u96 96),Z1259,Z1259⟩,⟨(R u106 Z2168 106),(R (R Z5719 u38 38) u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3008 106),(R Z6562 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4218 u38 38) u84 84),Z7709,(R u15 Z525 15)⟩,⟨(R u28 Z1399 28),(R Z5143 u96 96),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2364,Z5871,Z2364,Z2364⟩,⟨Z3226,Z6744,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z742 79),(R Z4590 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1551 u86 86),(R (R Z5277 u38 38) u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2541,(R (R Z6096 u70 70) u118 118),Z2541,Z2541⟩,⟨Z3397,(R Z6907 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7136,(R u65 Z126 65)⟩,⟨Z1023,(R (R Z4926 u84 84) u96 96),Z1023,Z1023⟩,⟨Z1955,(R Z5543 u36 36),Z1955,Z1955⟩,⟨(R u63 Z2826 63),Z6306,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4010 u36 36),Z7296,(R u40 Z357 40)⟩,⟨(R u28 Z1292 28),Z5035,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2189,(R Z5752 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6608,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4290 u86 86),(R Z7768 u118 118),(R Z587 u44 44)⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨(R u106 Z2386 106),Z5964,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3254 127),Z6775,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4708,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u118 118),Z6148,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3467,(R Z6937 u70 70),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z7013 u70 70),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4783 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5359 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6194,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z188 u84 84),Z3793,Z7184,(R Z188 u84 84)⟩,⟨Z1095,Z4964,Z1095,Z1095⟩,⟨(R Z2025 u104 104),(R Z5605 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2914 49),Z6428,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4108,Z7422,(R u65 Z447 65)⟩,⟨Z1324,(R Z5071 u84 84),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5782 u36 36),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3153 127),Z6700,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4408,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,(R (R Z5236 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u40 Z2468 40),(R Z6030 u70 70),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3291 127),Z6838,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z7050,(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4866 u36 36),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1847,(R (R Z5382 u38 38) u86 86),Z1847,Z1847⟩,⟨(R Z2699 u84 84),(R Z6227 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,Z7226,(R u65 Z238 65)⟩,⟨Z1174,Z4989,Z1174,Z1174⟩,⟨(R Z2104 u42 42),Z5683,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2990 u42 42),(R Z6528 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z497,Z4184,Z7596,Z497⟩,⟨Z1382,Z5113,Z1382,Z1382⟩,⟨Z2330,(R Z5813 u38 38),Z2330,Z2330⟩,⟨Z3196,(R Z6725 u70 70),Z3196,Z3196⟩⟩,⟨⟨Z713,Z4508,Z713,Z713⟩,⟨Z1517,(R (R Z5264 u84 84) u96 96),Z1517,Z1517⟩,⟨(R u113 Z2528 113),(R Z6070 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3345,(R Z6883 u118 118),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z7104,Z88⟩,⟨(R Z966 u84 84),Z4909,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R (R Z5464 u36 36) u38 38),Z1899,Z1899⟩,⟨Z2771,Z6264,Z2771,Z2771⟩⟩,⟨⟨(R u15 Z320 15),Z3878,Z7264,(R u15 Z320 15)⟩,⟨Z1265,(R Z5018 u36 36),Z1265,Z1265⟩,⟨(R u106 Z2172 106),(R (R Z5723 u38 38) u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3013,Z6567,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z543 79),(R Z4246 u84 84),(R Z7721 u118 118),(R u79 Z543 79)⟩,⟨(R u28 Z1403 28),(R (R Z5148 u36 36) u38 38),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5922,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3234 63),Z6749,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4610 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5283 u38 38) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6103,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3415,(R Z6914 u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,Z7148,(R u65 Z130 65)⟩,⟨Z1063,(R Z4931 u84 84),Z1063,Z1063⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5550 u36 36),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),Z6328,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4038,(R Z7305 u118 118),(R Z374 u24 24)⟩,⟨Z1298,Z5045,Z1298,Z1298⟩,⟨(R Z2212 u44 44),(R (R Z5757 u36 36) u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,(R Z6623 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z602,(R Z4302 u86 86),Z7804,Z602⟩,⟨Z1470,(R (R Z5195 u84 84) u86 86),Z1470,Z1470⟩,⟨Z2390,Z5988,Z2390,Z2390⟩,⟨(R u127 Z3258 127),Z6784,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4720,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5327 u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2598 49),Z6160,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z6968 u70 70),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R (R Z7025 u70 70) u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4816 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,(R (R (R Z5364 u38 38) u86 86) u96 96),Z1796,Z1796⟩,⟨(R Z2672 u36 36),Z6200,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z192 u84 84),Z3800,Z7191,(R Z192 u84 84)⟩,⟨Z1129,(R Z4970 u38 38),Z1129,Z1129⟩,⟨(R u40 Z2038 40),(R Z5615 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2930 49),(R Z6444 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,(R Z4128 u86 86),Z7444,Z455⟩,⟨Z1334,(R Z5076 u86 86),Z1334,Z1334⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5786 u36 36),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3164 127),Z6708,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨Z1505,(R Z5243 u84 84),Z1505,Z1505⟩,⟨(R Z2504 u104 104),(R Z6036 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3296 127),(R Z6854 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7057,(R u1 Z41 1)⟩,⟨Z922,(R Z4872 u38 38),Z922,Z922⟩,⟨Z1854,(R (R Z5387 u38 38) u86 86),Z1854,Z1854⟩,⟨(R u49 Z2706 49),Z6232,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z255,Z3843,(R Z7246 u118 118),Z255⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5000,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2110 106),Z5707,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2997 106),Z6539,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4190 u84 84) u86 86),Z7631,(R u106 Z501 106)⟩,⟨(R Z1389 u92 92),(R Z5127 u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2343,Z5828,Z2343,Z2343⟩,⟨Z3200,(R Z6730 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z720,(R Z4548 u96 96),Z720,Z720⟩,⟨Z1532,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1532,Z1532⟩,⟨(R u113 Z2532 113),(R Z6080 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3355,(R Z6890 u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,Z7120,(R u1 Z101 1)⟩,⟨Z974,Z4916,Z974,Z974⟩,⟨Z1906,(R Z5521 u96 96),Z1906,Z1906⟩,⟨(R Z2778 u38 38),Z6280,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3884,Z7280,(R u79 Z335 79)⟩,⟨Z1283,(R Z5023 u38 38),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5730 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3025 63),Z6580,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4260 u86 86),(R Z7730 u118 118),(R u79 Z551 79)⟩,⟨(R u28 Z1407 28),(R Z5154 u36 36),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2377,(R Z5947 u118 118),Z2377,Z2377⟩,⟨(R u63 Z3244 63),Z6755,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4634,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5291 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6112,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R Z6921 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z162,Z3758,(R Z7161 u118 118),Z162⟩,⟨(R Z1071 u86 86),(R Z4935 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1978 40),(R Z5558 u38 38),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2849 127),(R Z6342 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,(R Z4056 u84 84),Z7343,Z406⟩,⟨(R u28 Z1302 28),Z5052,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u108 Z2224 108),(R Z5762 u36 36),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3105 108),Z6660,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4308 u86 86),Z7837,(R Z612 u92 92)⟩,⟨Z1480,(R (R (R Z5199 u38 38) u84 84) u86 86),Z1480,Z1480⟩,⟨Z2394,Z6000,Z2394,Z2394⟩,⟨(R u127 Z3263 127),Z6792,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4740 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5337 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2621 113),Z6167,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R Z6984 u70 70),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R Z6992 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),(R Z4758 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u106 Z1756 106),(R (R Z5343 u38 38) u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2633 113),Z6175,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3763,Z7171,(R Z167 u36 36)⟩,⟨Z1082,(R (R Z4942 u36 36) u86 86),Z1082,Z1082⟩,⟨Z1989,Z5584,Z1989,Z1989⟩,⟨(R u40 Z2862 40),Z6348,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z426 1),Z4074,(R Z7360 u118 118),(R u1 Z426 1)⟩,⟨Z1307,(R Z5058 u84 84),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5767 u36 36),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3124,Z6671,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),(R Z4330 u36 36),(R Z7849 u118 118),(R u15 Z634 15)⟩,⟨Z1492,(R (R Z5207 u84 84) u86 86),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6019,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z6829,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7035 u70 70),(R u65 Z28 65)⟩,⟨Z886,(R Z4857 u96 96),Z886,Z886⟩,⟨Z1810,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1810,Z1810⟩,⟨Z2685,Z6212,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z201 1),Z3816,Z7199,(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R Z4980 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5654 u38 38) u96 96),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u113 Z2953 113),Z6512,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4144,(R Z7459 u118 118),(R Z484 u42 42)⟩,⟨Z1339,(R Z5084 u86 86),Z1339,Z1339⟩,⟨Z2302,(R Z5802 u38 38),Z2302,Z2302⟩,⟨Z3182,(R Z6714 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z688,Z4454,Z688,Z688⟩,⟨Z1510,(R (R Z5248 u36 36) u84 84),Z1510,Z1510⟩,⟨(R u49 Z2517 49),(R Z6050 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,(R Z6872 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z7071,(R u65 Z63 65)⟩,⟨Z940,Z4878,Z940,Z940⟩,⟨(R Z1867 u104 104),(R Z5404 u86 86),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2724,Z6250,Z2724,Z2724⟩⟩,⟨⟨(R Z272 u38 38),Z3861,(R Z7255 u118 118),(R Z272 u38 38)⟩,⟨Z1235,(R Z5008 u96 96),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5715 u36 36) u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3005 106),Z6556,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z512,(R (R Z4213 u36 36) u84 84),Z7702,Z512⟩,⟨(R u28 Z1396 28),Z5137,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2351,Z5863,Z2351,Z2351⟩,⟨Z3219,Z6739,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z730 15),(R Z4578 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5274 u36 36) u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6092 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,(R Z6901 u70 70),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,Z7127,(R u65 Z116 65)⟩,⟨(R u28 Z985 28),(R Z4923 u84 84),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1920,(R Z5540 u96 96),Z1920,Z1920⟩,⟨(R u63 Z2815 63),Z6291,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4002,(R Z7290 u118 118),(R u79 Z346 79)⟩,⟨(R u28 Z1289 28),(R Z5028 u38 38),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u106 Z2181 106),(R Z5748 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3051 127),(R Z6596 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z565,(R (R Z4276 u36 36) u86 86),Z7763,Z565⟩,⟨(R u28 Z1412 28),(R Z5163 u38 38),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2382,Z5960,Z2382,Z2382⟩,⟨(R u127 Z3251 127),(R Z6762 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5305 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),Z6132,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3463,(R (R Z6930 u70 70) u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R Z7006 u70 70),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4774 u36 36) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1782,(R (R Z5352 u86 86) u96 96),Z1782,Z1782⟩,⟨Z2645,Z6190,Z2645,Z2645⟩⟩,⟨⟨Z178,Z3771,Z7178,Z178⟩,⟨Z1086,(R Z4949 u86 86),Z1086,Z1086⟩,⟨Z2016,(R (R Z5599 u38 38) u96 96),Z2016,Z2016⟩,⟨(R u88 Z2903 88),Z6412,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4088 u38 38),(R Z7395 u118 118),(R u65 Z440 65)⟩,⟨Z1321,(R (R Z5064 u38 38) u84 84),Z1321,Z1321⟩,⟨(R u108 Z2277 108),(R Z5779 u36 36),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u63 Z3140 63),(R Z6695 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4370,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,(R (R Z5225 u36 36) u84 84),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6025,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z6835,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7042,(R u65 Z34 65)⟩,⟨Z910,(R Z4863 u36 36),Z910,Z910⟩,⟨Z1815,(R (R Z5379 u36 36) u86 86),Z1815,Z1815⟩,⟨(R Z2696 u84 84),Z6223,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,Z7223,(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z4986,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,(R Z5662 u96 96),Z2083,Z2083⟩,⟨Z2978,Z6524,Z2978,Z2978⟩⟩,⟨⟨(R u106 Z489 106),Z4168,(R Z7488 u118 118),(R u106 Z489 106)⟩,⟨(R u28 Z1345 28),(R Z5104 u96 96),(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨Z2319,(R Z5810 u38 38),Z2319,Z2319⟩,⟨Z3192,(R Z6721 u70 70),Z3192,Z3192⟩⟩,⟨⟨Z694,(R Z4478 u38 38),Z694,Z694⟩,⟨Z1514,(R (R Z5260 u84 84) u96 96),Z1514,Z1514⟩,⟨(R u113 Z2525 113),(R Z6063 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,Z6880,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,Z7081,(R u65 Z70 65)⟩,⟨Z963,(R Z4905 u86 86),Z963,Z963⟩,⟨(R Z1893 u38 38),Z5430,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6256,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3874,Z7261,(R u15 Z315 15)⟩,⟨Z1260,(R (R Z5012 u36 36) u38 38),Z1260,Z1260⟩,⟨(R u106 Z2169 106),(R (R Z5720 u38 38) u96 96),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3009,(R Z6563 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z530 15),(R Z4222 u84 84),(R Z7710 u118 118),(R u15 Z530 15)⟩,⟨(R u28 Z1400 28),(R Z5144 u96 96),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5882,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3227 u118 118),(R Z6746 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4604 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5280 u38 38) u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),(R Z6098 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3405,(R Z6908 u70 70),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7141,(R u65 Z127 65)⟩,⟨Z1025,(R (R Z4927 u36 36) u84 84),Z1025,Z1025⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5547 u36 36),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2829,Z6311,Z2829,Z2829⟩⟩,⟨⟨Z364,Z4017,Z7297,Z364⟩,⟨Z1293,Z5042,Z1293,Z1293⟩,⟨Z2203,(R (R Z5753 u36 36) u38 38),Z2203,Z2203⟩,⟨(R u127 Z3062 127),Z6616,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z593,(R Z4294 u86 86),(R Z7774 u118 118),Z593⟩,⟨Z1452,Z5188,Z1452,Z1452⟩,⟨(R u106 Z2387 106),Z5966,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3255 127),Z6776,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4710,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6153,Z2594,Z2594⟩,⟨Z3488,(R Z6943 u70 70),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R (R Z7014 u70 70) u118 118),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4789 u36 36) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5361 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2669,Z6195,Z2669,Z2669⟩⟩,⟨⟨Z189,Z3794,Z7185,Z189⟩,⟨Z1096,Z4966,Z1096,Z1096⟩,⟨(R Z2027 u104 104),(R Z5606 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6436,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4116,Z7434,(R u65 Z449 65)⟩,⟨Z1331,(R Z5072 u84 84),Z1331,Z1331⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5783 u36 36),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3154 127),(R Z6703 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4414,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1502,(R (R Z5237 u36 36) u84 84),Z1502,Z1502⟩,⟨(R u40 Z2469 40),(R Z6032 u70 70),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3292 127),(R Z6846 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R Z7051 u118 118),(R u1 Z38 1)⟩,⟨(R Z914 u84 84),(R Z4867 u36 36),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1848,(R (R Z5384 u38 38) u86 86),Z1848,Z1848⟩,⟨Z2700,(R Z6228 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3831,Z7239,(R u65 Z239 65)⟩,⟨Z1181,Z4990,Z1181,Z1181⟩,⟨(R Z2105 u42 42),Z5694,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2992,Z6530,Z2992,Z2992⟩⟩,⟨⟨(R u106 Z498 106),Z4186,Z7604,(R u106 Z498 106)⟩,⟨Z1383,Z5114,Z1383,Z1383⟩,⟨Z2338,Z5824,Z2338,Z2338⟩,⟨Z3197,(R Z6727 u70 70),Z3197,Z3197⟩⟩,⟨⟨Z716,Z4510,Z716,Z716⟩,⟨Z1518,(R (R Z5265 u84 84) u96 96),Z1518,Z1518⟩,⟨(R u113 Z2529 113),(R Z6072 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R Z6884 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,Z7106,(R u1 Z89 1)⟩,⟨(R Z967 u84 84),(R Z4910 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,Z5495,Z1900,Z1900⟩,⟨(R Z2774 u38 38),Z6270,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,Z7269,(R u79 Z328 79)⟩,⟨Z1273,(R Z5019 u36 36),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5724 u38 38) u96 96),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3018,Z6568,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z544 79),(R Z4248 u84 84),Z7727,(R u79 Z544 79)⟩,⟨(R u28 Z1404 28),(R Z5149 u36 36),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2374 u38 38) u42 42),Z5930,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3235 63),Z6751,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4616 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5284 u38 38) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6104,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R (R Z6915 u70 70) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3747,Z7151,Z141⟩,⟨Z1064,(R Z4932 u84 84),Z1064,Z1064⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5553 u38 38),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2841 127),Z6336,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4042,Z7306,(R u88 Z385 88)⟩,⟨(R u28 Z1299 28),Z5047,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2214 u44 44),(R (R Z5758 u36 36) u38 38),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3073,(R Z6624 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u108 Z604 108),(R Z4305 u86 86),(R Z7813 u118 118),(R u108 Z604 108)⟩,⟨Z1471,(R (R Z5196 u84 84) u86 86),Z1471,Z1471⟩,⟨(R u106 Z2391 106),Z5991,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3259 127),Z6785,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4732,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5328 u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2606 49),(R Z6163 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3495,(R Z6970 u70 70),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7031 u70 70),(R u65 Z24 65)⟩,⟨Z864,Z4824,Z864,Z864⟩,⟨Z1797,(R (R Z5369 u86 86) u96 96),Z1797,Z1797⟩,⟨(R Z2673 u36 36),Z6203,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z193 u84 84),Z3803,Z7192,(R Z193 u84 84)⟩,⟨Z1141,Z4974,Z1141,Z1141⟩,⟨(R u40 Z2039 40),(R Z5623 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2932 49),Z6448,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z4136,Z7450,Z459⟩,⟨(R Z1335 u92 92),(R (R Z5077 u86 86) u96 96),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u108 Z2287 108),(R Z5791 u38 38),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3165 127),(R Z6710 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z676,(R Z4426 u96 96),Z676,Z676⟩,⟨Z1506,(R Z5244 u84 84),Z1506,Z1506⟩,⟨(R u49 Z2509 49),(R Z6038 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),Z6859,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z7065,(R u1 Z42 1)⟩,⟨Z925,(R Z4873 u38 38),Z925,Z925⟩,⟨(R u108 Z1858 108),(R (R Z5388 u38 38) u86 86),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2707 49),Z6234,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z261,Z3847,Z7247,Z261⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5002 u36 36) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3001 106),Z6540,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4191 u84 84) u86 86),(R Z7632 u118 118),(R u106 Z503 106)⟩,⟨(R Z1390 u92 92),(R Z5128 u36 36),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,Z5853,Z2344,Z2344⟩,⟨Z3201,Z6731,Z3201,Z3201⟩⟩,⟨⟨(R Z721 u70 70),(R Z4550 u96 96),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1533,(R (R Z5269 u36 36) u84 84),Z1533,Z1533⟩,⟨(R u113 Z2533 113),(R Z6086 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R Z6897 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,Z7122,(R u1 Z103 1)⟩,⟨(R u28 Z978 28),Z4917,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1911,Z5530,Z1911,Z1911⟩,⟨(R Z2779 u38 38),Z6282,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3885,(R Z7281 u118 118),(R u79 Z340 79)⟩,⟨Z1285,(R Z5024 u38 38),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5738 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3035 63),Z6587,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4262 u86 86),Z7731,(R u79 Z555 79)⟩,⟨(R u28 Z1408 28),(R Z5155 u36 36),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2378,(R Z5955 u70 70),Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z6756,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4637,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5299 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6120,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R Z6922 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3759,Z7162,(R Z163 u36 36)⟩,⟨(R Z1072 u86 86),(R Z4936 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1980 40),Z5564,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2850 127),(R Z6343 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4058 u86 86),Z7347,(R u1 Z414 1)⟩,⟨(R u28 Z1303 28),Z5053,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2241,(R Z5763 u36 36),Z2241,Z2241⟩,⟨(R u108 Z3109 108),Z6663,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z618,(R Z4310 u86 86),(R Z7838 u118 118),Z618⟩,⟨Z1481,(R (R Z5200 u84 84) u86 86),Z1481,Z1481⟩,⟨Z2398,Z6007,Z2398,Z2398⟩,⟨Z3264,Z6807,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z768 15),(R Z4742 u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z1749 106),(R Z5338 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2622 113),Z6168,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3521,(R Z6988 u70 70),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R Z6998 u70 70),(R u1 Z7 1)⟩,⟨(R u79 Z791 79),(R Z4759 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z1758 106),(R Z5344 u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2634 113),Z6176,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z172,Z3764,(R Z7172 u118 118),Z172⟩,⟨Z1083,(R Z4944 u86 86),Z1083,Z1083⟩,⟨Z1990,Z5586,Z1990,Z1990⟩,⟨(R u40 Z2871 40),Z6408,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z429,(R Z4078 u96 96),(R Z7368 u118 118),Z429⟩,⟨Z1308,(R Z5061 u84 84),Z1308,Z1308⟩,⟨(R u108 Z2273 108),(R Z5774 u36 36),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3127 63),Z6672,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4334 u38 38),(R Z7851 u118 118),(R u79 Z645 79)⟩,⟨Z1494,(R (R Z5212 u36 36) u84 84),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6020,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z6830,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R (R Z7036 u70 70) u118 118),(R u65 Z29 65)⟩,⟨Z887,(R (R Z4859 u36 36) u38 38),Z887,Z887⟩,⟨Z1812,(R (R Z5374 u36 36) u86 86),Z1812,Z1812⟩,⟨Z2690,Z6218,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z207 1),Z3817,(R Z7200 u118 118),(R u1 Z207 1)⟩,⟨(R Z1154 u24 24),(R Z4981 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5655 u96 96),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u113 Z2956 113),Z6518,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4146 u96 96),(R Z7484 u118 118),(R Z485 u42 42)⟩,⟨(R Z1340 u92 92),(R Z5086 u86 86),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2303,(R Z5803 u38 38),Z2303,Z2303⟩,⟨Z3186,(R Z6715 u70 70),Z3186,Z3186⟩⟩,⟨⟨Z689,Z4462,Z689,Z689⟩,⟨Z1511,(R Z5256 u84 84),Z1511,Z1511⟩,⟨(R u49 Z2518 49),(R Z6052 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3321,Z6873,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,Z7078,(R u65 Z64 65)⟩,⟨Z941,Z4890,Z941,Z941⟩,⟨Z1871,(R Z5413 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6252,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3866,Z7256,(R Z273 u38 38)⟩,⟨Z1241,(R Z5009 u96 96),Z1241,Z1241⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5716 u36 36) u96 96),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3006,Z6559,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4214 u36 36) u84 84),(R Z7703 u118 118),(R u15 Z518 15)⟩,⟨(R u28 Z1397 28),(R (R Z5138 u36 36) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2352,Z5864,Z2352,Z2352⟩,⟨(R Z3224 u118 118),Z6740,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4584 u36 36),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1549 u96 96),(R (R Z5275 u36 36) u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2538 113),(R (R Z6094 u70 70) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z6902 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z7133,(R u65 Z117 65)⟩,⟨Z986,(R Z4924 u84 84),Z986,Z986⟩,⟨Z1922,(R Z5541 u96 96),Z1922,Z1922⟩,⟨(R u63 Z2820 63),Z6292,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z353,(R Z4006 u96 96),Z7291,Z353⟩,⟨(R u28 Z1290 28),Z5030,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u106 Z2182 106),(R Z5750 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3056 127),Z6599,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z576,(R (R Z4278 u38 38) u86 86),(R Z7766 u118 118),Z576⟩,⟨(R u28 Z1413 28),(R Z5164 u38 38),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2383,Z5961,Z2383,Z2383⟩,⟨(R u127 Z3252 127),Z6763,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4696,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),Z6136,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3464,(R Z6935 u70 70),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3553,(R (R Z7007 u70 70) u118 118),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4775 u38 38) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,(R (R Z5353 u36 36) u86 86),Z1783,Z1783⟩,⟨Z2647,Z6191,Z2647,Z2647⟩⟩,⟨⟨Z180,Z3773,Z7179,Z180⟩,⟨Z1093,(R Z4950 u86 86),Z1093,Z1093⟩,⟨Z2019,(R Z5600 u96 96),Z2019,Z2019⟩,⟨(R (R Z2906 u104 104) u118 118),Z6416,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,Z7413,(R u65 Z441 65)⟩,⟨Z1322,(R Z5069 u84 84),Z1322,Z1322⟩,⟨(R u108 Z2278 108),(R Z5780 u36 36),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3151 127),(R Z6696 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4378 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R (R Z5226 u38 38) u84 84),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6027,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),Z6836,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7047,Z35⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4864 u36 36),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1817,(R (R Z5380 u36 36) u86 86),Z1817,Z1817⟩,⟨(R Z2697 u84 84),Z6224,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,Z7224,(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),Z4987,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2096,(R (R Z5663 u36 36) u38 38),Z2096,Z2096⟩,⟨(R Z2986 u42 42),(R Z6526 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),Z4172,Z7587,(R u106 Z492 106)⟩,⟨Z1355,Z5110,Z1355,Z1355⟩,⟨Z2326,(R Z5811 u38 38),Z2326,Z2326⟩,⟨Z3194,(R Z6722 u70 70),Z3194,Z3194⟩⟩,⟨⟨Z695,Z4494,Z695,Z695⟩,⟨Z1515,(R (R Z5262 u84 84) u96 96),Z1515,Z1515⟩,⟨(R u113 Z2526 113),(R Z6064 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z6881 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z7096,(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z4907,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5443 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6260,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3875,Z7262,(R u15 Z317 15)⟩,⟨Z1262,(R Z5013 u36 36),Z1262,Z1262⟩,⟨(R u106 Z2170 106),(R (R Z5721 u38 38) u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3010 106),(R Z6564 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4238 u84 84),Z7719,(R u15 Z531 15)⟩,⟨(R u28 Z1401 28),(R Z5146 u96 96),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5886,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3228 u118 118),Z6747,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4606 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1553,(R (R Z5281 u38 38) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2543 49),(R Z6099 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R Z6909 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7142,(R u65 Z128 65)⟩,⟨Z1046,(R (R Z4928 u38 38) u84 84),Z1046,Z1046⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5548 u36 36),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2834 127),Z6312,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4018,Z7298,(R u40 Z366 40)⟩,⟨Z1296,Z5043,Z1296,Z1296⟩,⟨Z2204,(R (R Z5755 u36 36) u38 38),Z2204,Z2204⟩,⟨(R u127 Z3063 127),Z6619,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4296 u86 86),(R Z7792 u118 118),(R u108 Z595 108)⟩,⟨Z1464,Z5192,Z1464,Z1464⟩,⟨Z2388,Z5968,Z2388,Z2388⟩,⟨(R u127 Z3256 127),(R Z6777 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4716,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6156,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,(R (R Z6944 u70 70) u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7015 u70 70),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4790 u38 38) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5362 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),Z6196,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z190 u84 84),Z3797,(R Z7186 u118 118),(R Z190 u84 84)⟩,⟨(R Z1098 u24 24),(R Z4968 u96 96),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5607 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),Z6440,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4120,Z7441,(R u65 Z450 65)⟩,⟨Z1332,(R Z5074 u86 86),Z1332,Z1332⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5784 u36 36),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3162 127),(R Z6704 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4416,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5238 u38 38) u84 84),Z1503,Z1503⟩,⟨(R Z2477 u44 44),(R Z6034 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3293 127),Z6848,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7052,(R u1 Z39 1)⟩,⟨(R Z915 u86 86),(R Z4868 u38 38),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u108 Z1852 108),(R (R Z5385 u38 38) u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2701 49),Z6230,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3832,Z7240,(R Z244 u70 70)⟩,⟨(R u88 Z1218 88),(R Z4991 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2107 u42 42),Z5701,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2994 106),Z6535,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z499,Z4188,Z7611,Z499⟩,⟨Z1387,(R Z5116 u96 96),Z1387,Z1387⟩,⟨Z2341,Z5825,Z2341,Z2341⟩,⟨Z3198,(R Z6728 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4520 u38 38) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1519,(R (R Z5266 u84 84) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2530 113),(R Z6078 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z6885 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,Z7118,(R u1 Z91 1)⟩,⟨(R u28 Z972 28),(R Z4911 u36 36),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1901,(R Z5510 u96 96),Z1901,Z1901⟩,⟨(R Z2776 u38 38),Z6272,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R Z7270 u118 118),(R u79 Z331 79)⟩,⟨Z1274,(R Z5020 u36 36),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5726 u96 96),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3023 63),Z6572,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4254 u86 86),(R Z7728 u118 118),(R u79 Z545 79)⟩,⟨(R u28 Z1405 28),(R Z5152 u36 36),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u106 Z2375 106),Z5938,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3237 63),Z6753,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4617 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5288 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6106,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z6916 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3749,Z7159,Z146⟩,⟨Z1065,(R Z4933 u84 84),Z1065,Z1065⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5555 u38 38),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2846 127),Z6339,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4052,Z7321,(R u88 Z396 88)⟩,⟨(R u28 Z1300 28),Z5049,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u108 Z2217 108),(R (R Z5759 u36 36) u38 38),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,Z6628,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z606 108),(R Z4306 u86 86),Z7814,(R u108 Z606 108)⟩,⟨Z1478,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1478,Z1478⟩,⟨(R u106 Z2392 106),Z5992,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3260 127),Z6789,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4734 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5329 u86 86) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2608 49),(R Z6164 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,(R Z6982 u70 70),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R (R Z7032 u70 70) u118 118),(R u65 Z25 65)⟩,⟨Z875,(R (R Z4849 u36 36) u96 96),Z875,Z875⟩,⟨Z1798,(R (R Z5370 u86 86) u96 96),Z1798,Z1798⟩,⟨Z2678,Z6204,Z2678,Z2678⟩⟩,⟨⟨Z194,Z3810,Z7193,Z194⟩,⟨Z1142,Z4975,Z1142,Z1142⟩,⟨(R u40 Z2040 40),Z5638,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2940 113),Z6495,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4138,(R Z7451 u118 118),(R Z481 u42 42)⟩,⟨(R Z1336 u92 92),(R (R Z5078 u36 36) u86 86),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u108 Z2293 108),(R Z5792 u38 38),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3166 127),(R Z6711 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z678,(R Z4430 u36 36),Z678,Z678⟩,⟨Z1507,(R Z5245 u84 84),Z1507,Z1507⟩,⟨(R u49 Z2510 49),(R Z6040 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3316 u96 96),(R Z6861 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R Z7066 u118 118),(R u1 Z43 1)⟩,⟨Z926,(R Z4874 u38 38),Z926,Z926⟩,⟨(R u108 Z1859 108),(R (R Z5389 u38 38) u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2712 49),Z6236,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3848,Z7248,(R Z269 u38 38)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5003 u38 38) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2116 106),(R (R Z5709 u36 36) u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3002,Z6547,Z3002,Z3002⟩⟩,⟨⟨(R u106 Z504 106),(R Z4202 u84 84),Z7689,(R u106 Z504 106)⟩,⟨(R Z1392 u92 92),(R Z5129 u38 38),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2345,Z5855,Z2345,Z2345⟩,⟨Z3203,Z6733,Z3203,Z3203⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4554 u36 36) u38 38),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1536,(R (R Z5271 u36 36) u84 84),Z1536,Z1536⟩,⟨(R u113 Z2534 113),(R Z6088 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R Z6898 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7124,(R u1 Z104 1)⟩,⟨(R u28 Z979 28),Z4919,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1912,Z5531,Z1912,Z1912⟩,⟨Z2806,(R Z6286 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3886,Z7287,(R u79 Z341 79)⟩,⟨Z1286,(R Z5025 u38 38),Z1286,Z1286⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5739 u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3036 63),Z6588,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4266 u86 86),(R Z7732 u118 118),(R u79 Z556 79)⟩,⟨(R u28 Z1409 28),(R Z5156 u36 36),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u106 Z2379 106),(R Z5956 u70 70),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3248 127),Z6758,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4638,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),(R Z5301 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),Z6125,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z6923 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3760,(R Z7168 u118 118),(R Z164 u36 36)⟩,⟨(R Z1074 u86 86),(R Z4938 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1981 40),Z5577,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z2852 127),(R Z6344 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4060 u86 86),Z7350,(R u1 Z415 1)⟩,⟨(R u28 Z1304 28),Z5054,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5764 u36 36),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3111 108),Z6664,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4314,(R Z7840 u118 118),(R u15 Z621 15)⟩,⟨Z1482,(R (R Z5204 u84 84) u86 86),Z1482,Z1482⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z6810,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z785 79),Z4747,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z1752 106),(R Z5339 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2623 113),Z6170,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3524,(R Z6989 u70 70),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30333 ok30333)
