import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s30651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 8560172037099036901396) (lf 57349)) (node (lf 1315073083908046852) (lf 1080943082923098128) (lf 8560226106682844512324) (lf 1315073083908046852)) (node (lf 1630279) (lf 105561170116672) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 115461539594322) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3342663) (lf 936856480001851428) (lf 13624270987)) (node (lf 10994736874783047434250) (lf 6443073560) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625468941) (lf 105015708942344) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 846767993437601800) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3408255) (lf 990893079265738800) (lf 12013707411)) (node (lf 16443220147) (lf 963856090218020892) (lf 16443220147) (lf 16443220147)) (node (lf 51132995624981) (lf 1044940126843371540) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 945864778902454280) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 51131384569877) (lf 10939727968) (lf 8117504239017405317170) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 927837185985052718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 945860937054306354) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 9002893890470824935436) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335435) (lf 3195173) (lf 945837292856688660) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 85769960259608) (lf 8560235114981610897478) (lf 88859811120682653817520134)) (node (lf 663623) (lf 131948912312396) (lf 663623) (lf 663623)) (node (lf 7852564549) (lf 1099005860212703327) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246853) (lf 3490139) (lf 1044956066809085988) (lf 10537246853)) (node (lf 1433647) (lf 119853210615832) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 127550328922120) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 101158828245000) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670547) (lf 95668450738200) (lf 1044942872669356080) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 8855220874082240544808) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785941) (lf 111057050353700) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 1044950569250865160) (lf 8121147495) (lf 8121147495))) (node (node (lf 121508719730829) (lf 79172890460176) (lf 7674728341350577111096) (lf 121508719730829)) (node (lf 1581245) (lf 837769594302578742) (lf 1581245) (lf 1581245)) (node (lf 68725987057755) (lf 945860937725395004) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 1044912086612508684) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 801734195516096548) (lf 13221666949)) (node (lf 22542605918217) (lf 954858784151683096) (lf 990906274479308880) (lf 22542605918217)) (node (lf 1663051) (lf 1080980466855444564) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1098955282677071880) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892968591) (lf 3260771) (lf 7231970444888118886438) (lf 13892968591)) (node (lf 35737416622121) (lf 9297915703657241051164) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418129) (lf 882810539720867852) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279994892218925104) (lf 990889780730806280) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 963870385950048390) (lf 92369916264488) (lf 114356457701424) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 954855485617045544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 105014501408806) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032761) (lf 76969035464716) (lf 8121032761) (lf 8121032761))) (node (node (lf 1564833) (lf 8855193839290336739344) (lf 7305793462074738245692) (lf 1564833)) (node (lf 1564859) (lf 864793389479493690) (lf 1564859) (lf 1564859)) (node (lf 105181121531399715726983244) (lf 107764958199876) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658067553) (lf 765693307761541140) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1677860873) (lf 3277117) (lf 891810587452260388) (lf 1677860873)) (node (lf 57727649128457) (lf 102261024309272) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 105014769737770) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461608) (lf 91262015537160) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87970662170764) (lf 3228021) (lf 7231925411090868355114) (lf 87970662170764)) (node (lf 11289668611578869858322) (lf 864776895462899740) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102158438020456222074355730) (lf 1098955282677751820) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 936852081955274760) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537361547) (lf 1080966176089964602) (lf 8117450195821876772914) (lf 10537361547)) (node (lf 12953526441) (lf 7084369475098456277038) (lf 12953526441) (lf 12953526441)) (node (lf 794709) (lf 111063492804656) (lf 794709) (lf 794709)) (node (lf 16846119099) (lf 7231925394598193938444) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346521) (lf 837748701971038224) (lf 990895279363031100) (lf 4362346521)) (node (lf 581699) (lf 981890277923455040) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 1044946171204460618) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 7305739396888977145876) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 891794097328144404) (lf 155659)) (node (lf 1315106069256880132) (lf 9298239956233342550032) (lf 8560235113882099269700) (lf 1315106069256880132)) (node (lf 98531217821735768159698950) (lf 1135012667536113728) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 1044956066809086015) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3342667) (lf 1098986069003108388) (lf 1155085)) (node (lf 15772016811) (lf 113256140750872) (lf 15772016811) (lf 15772016811)) (node (lf 114912858300615) (lf 108864469516296) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314408012) (lf 990883183660941320) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 882808885621522480) (lf 12013756563)) (node (lf 16443187349) (lf 9298140883638609985564) (lf 16443187349) (lf 16443187349)) (node (lf 6241820741) (lf 81371108990996) (lf 6241820741) (lf 6241820741)) (node (lf 13724936101522781798484) (lf 1098987168514752520) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85837127663780156267462668) (lf 756683904919994384) (lf 8560235103986494619698) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 954858786567913518) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139083) (lf 1098976173398417458) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 7674755338759085572108) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 872488965) (lf 3326245) (lf 9003001981259928535060) (lf 872488965)) (node (lf 100616656707719) (lf 837761893560287256) (lf 9003056051943247773766) (lf 100616656707719)) (node (lf 581641) (lf 1135039055815114828) (lf 581641) (lf 581641)) (node (lf 15638241477) (lf 76968229961736) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301739535) (lf 3277149) (lf 1099005860212703268) (lf 5301739535)) (node (lf 61026184060967) (lf 8053850136) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523155985) (lf 134148203733000) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911023) (lf 111055640854536) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295474325) (lf 105557613084696) (lf 945864778902454320) (lf 14295474325)) (node (lf 93696104730988573316399126) (lf 819747499211669544) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 127556167467044) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986798647) (lf 1098999263142838280) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414157133615939724) (lf 6862891436130552741904) (lf 8117459206319666413624) (lf 8117414157133615939724)) (node (lf 16980123837) (lf 8855301946572114755638) (lf 16980123837) (lf 16980123837)) (node (lf 51133398229021) (lf 891820484734795844) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 81367081975828) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617319431) (lf 3227955) (lf 101158828245028) (lf 2617319431)) (node (lf 57727649128487) (lf 1080959575597105176) (lf 8560280157574954451026) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 1135024762163822678) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 81367081844744) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 3178861) (lf 7674737338654227218470) (lf 26939175854093)) (node (lf 62126769446959) (lf 783712103512260636) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192721) (lf 909832137485139980) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 882806686598234120) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 31338296188949) (lf 95668450983982) (lf 1044956066809086000) (lf 31338296188949)) (node (lf 66524816023607) (lf 92367030419496) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951430) (lf 860288695306485802) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 936825693676011532) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 6862972500923845558288) (lf 8560172059089269456956) (lf 1564827)) (node (lf 35738222010417) (lf 102262635069498) (lf 35738222010417) (lf 35738222010417)) (node (lf 139103053766813) (lf 945864779774967878) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 936830091722620948) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1138699) (lf 3440961) (lf 1098976173398310948) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 105558217064472) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59929625469003) (lf 134153237332063) (lf 59929625469003) (lf 59929625469003)) (node (lf 131957033566376) (lf 101158828146696) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 114359947894926) (lf 3252619) (lf 8560199070791429079082) (lf 114359947894926)) (node (lf 12282388627) (lf 8855301932278463594524) (lf 12282388627) (lf 12282388627)) (node (lf 120410819158163) (lf 105013292957716) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 103361341259784) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111123) (lf 105561169879104) (lf 7674737345251296985138) (lf 14698111123)) (node (lf 32439015923739) (lf 7084387489496965791790) (lf 32439015923739) (lf 32439015923739)) (node (lf 696345) (lf 127556167467056) (lf 696345) (lf 696345)) (node (lf 68727732019261) (lf 7231952416195958210572) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6510092321) (lf 864770299735310352) (lf 7674737355146901635140) (lf 6510092321)) (node (lf 1630403) (lf 1135012667535753280) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 1098989372571549770) (lf 876645) (lf 876645)) (node (lf 3457287) (lf 8117396136133673811988) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 909808495837659156) (lf 1138821)) (node (lf 56628540153895) (lf 819740897712504856) (lf 990899677409542212) (lf 56628540153895)) (node (lf 963883583311200390) (lf 116554675683404) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 120959097733212) (lf 1876069) (lf 1876069))) (node (node (lf 9887797105876965343236) (lf 3162451) (lf 936859778536783908) (lf 9887797105876965343236)) (node (lf 102816082649227) (lf 116554675683352) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858267791) (lf 111057050353672) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 828755793682972680) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 837759150552727568) (lf 1044938474622779440) (lf 1220629)) (node (lf 134152768077972) (lf 1080949680529866780) (lf 134152768077972) (lf 134152768077972)) (node (lf 5704818709) (lf 12818186276) (lf 5704818709) (lf 5704818709)) (node (lf 16443662549) (lf 1044946171204288520) (lf 16443662549) (lf 16443662549))) (node (node (lf 121508719730843) (lf 864770297587499024) (lf 9003001997752602951730) (lf 121508719730843)) (node (lf 1423205656265465914) (lf 1080959575597514798) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 138003407790235) (lf 882806688410271800) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609204125884) (lf 9002920912068589207564) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1409392645) (lf 3506473) (lf 91262686642212) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 1080956277062172696) (lf 8560235117180634153034) (lf 6715398561535624495238)) (node (lf 5436383241) (lf 963883578008715342) (lf 5436383241) (lf 5436383241)) (node (lf 7047274567) (lf 846753699786227720) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3408225) (lf 936839987327270950) (lf 9731956875)) (node (lf 91277957943850287122137102) (lf 138546787581976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192783) (lf 666609717040283660) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 127550328537096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691192343) (lf 131952334995480) (lf 936859778536783920) (lf 3691192343)) (node (lf 101717107859607) (lf 837761896110571560) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 134148203995172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 666609713080860684) (lf 16577781975) (lf 16577781975))) (node (node (lf 778273) (lf 8855139796094808195088) (lf 8560226100085774745656) (lf 778273)) (node (lf 16980091037) (lf 8855364996966898057270) (lf 16980091037) (lf 16980091037)) (node (lf 53332555767837) (lf 945863686705791044) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 1044916484390027284) (lf 2023663) (lf 2023663)))) (node (node (node (lf 79187223900077411688054791) (lf 3424567) (lf 111055640854564) (lf 79187223900077411688054791)) (node (lf 31339370061861) (lf 864791188308672536) (lf 9003056064037875679324) (lf 31339370061861)) (node (lf 129207314800843) (lf 1135026961187078234) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098345) (lf 882786895388639240) (lf 8121098345) (lf 8121098345))) (node (node (lf 44533509398541) (lf 3285391) (lf 1044926380263669798) (lf 44533509398541)) (node (lf 62125695639569) (lf 7822239228152575868956) (lf 62125695639569) (lf 62125695639569)) (node (lf 131955422773392) (lf 945832893937762316) (lf 131955422773392) (lf 131955422773392)) (node (lf 1990771) (lf 945857082320945160) (lf 1990771) (lf 1990771))) (node (node (lf 3825410057) (lf 95668451344430) (lf 1099005860212703280) (lf 3825410057)) (node (lf 35737953443865) (lf 963862687287787560) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 945860936517435434) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 1098955282677268492) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564815) (lf 8855220860888101011472) (lf 8117477222917199183932) (lf 1564815)) (node (lf 96718788228421268288176160) (lf 9298122885732774887482) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 138553297944732) (lf 108858899685446) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 1098959680723877908) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2885902347) (lf 3547567) (lf 101162317971492) (lf 2885902347)) (node (lf 15570641062) (lf 981890277923356696) (lf 15570641062) (lf 15570641062)) (node (lf 59928820162629) (lf 105013292728328) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 111055640756232) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812111379) (lf 3187075) (lf 1044928579286925354) (lf 1812111379)) (node (lf 16308920467) (lf 981870486714155036) (lf 16308920467) (lf 16308920467)) (node (lf 8929206034056095482002) (lf 882810540257738772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 936856480001851400) (lf 16577880243) (lf 16577880243))) (node (node (lf 8043618171440365453450) (lf 113260637192270) (lf 9002902918560800620594) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 8855274920576303972398) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120967193) (lf 860288695843356722) (lf 8120967193) (lf 8120967193)) (node (lf 68727329366077) (lf 828739304498331660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105563922071696) (lf 927820693310636048) (lf 891820485607211076) (lf 105563922071696)) (node (lf 5704884293) (lf 8855392024062220468288) (lf 5704884293) (lf 5704884293)) (node (lf 942187) (lf 1044949469739343952) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 7674692292762348781588) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 936830093601931284) (lf 1204359)) (node (lf 56628540137479) (lf 963856087935844376) (lf 1098986069003436100) (lf 56628540137479)) (node (lf 5436399685) (lf 117655797940300) (lf 5436399685) (lf 5436399685)) (node (lf 7047258149) (lf 127556167499880) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537246859) (lf 3342675) (lf 990906273405468708) (lf 10537246859)) (node (lf 1540266) (lf 117654187327512) (lf 1540266) (lf 1540266)) (node (lf 8191291231262545068174) (lf 120959097602056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 945849385739436040) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981044251920580612) (lf 1080953530431176720) (lf 909834881834975280) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 7084333443002902364200) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 107764957872164) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547861) (lf 990906273405468680) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719763613) (lf 963849490866044944) (lf 8560136028093227171896) (lf 121508719763613)) (node (lf 12685107357) (lf 9298239972726016966702) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 105015709368376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 8560235083095773691916) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 990883183660941348) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 837765192095219736) (lf 9003056054142271029322) (lf 8486322024707295297670)) (node (lf 860241) (lf 963886876543598676) (lf 860241) (lf 860241)) (node (lf 6912794663) (lf 936825693675814920) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3514795) (lf 91266713255974) (lf 11745222795)) (node (lf 1071961176664260774) (lf 7822176177757792567324) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965261) (lf 860280996711710732) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991999184976) (lf 891810587452260360) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429642899) (lf 783715955829489692) (lf 1098989367538040880) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 864783493874843688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 882796792805621798) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8658034805) (lf 8117234002149041668108) (lf 8658034805) (lf 8658034805))) (node (node (lf 86441664369572614215221262) (lf 7084306408210998558736) (lf 8560280143281303289912) (lf 86441664369572614215221262)) (node (lf 516155) (lf 100063611977782) (lf 516155) (lf 516155)) (node (lf 68725718556749) (lf 1044942872669356095) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445859000902036996286) (lf 6789149498030877360148) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 127550328537124) (lf 13355901063)) (node (lf 57728185999397) (lf 100063611633688) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053955576127045770) (lf 138546787582048) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751488355205487820840) (lf 990873288056143880) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 936842186350526506) (lf 82209907429036952849072140)) (node (lf 11216124826914795094032) (lf 7822257242551085383708) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102158438020456222141603906) (lf 1044957718492545036) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 1098979471933243400) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107144219) (lf 100066497658934) (lf 7305793456577180106802) (lf 6107144219)) (node (lf 11511308765289750265880) (lf 1134999473396383784) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510272537) (lf 105015306240048) (lf 6510272537) (lf 6510272537)) (node (lf 16846315739) (lf 936825693676109836) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214830097) (lf 819734303461523472) (lf 8117504244514963456060) (lf 2214830097)) (node (lf 1153027620231151800) (lf 1080966173204283450) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778331) (lf 945866978798223434) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 7674647256766074994708) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10403029131) (lf 3293509) (lf 990895278289027108) (lf 10403029131)) (node (lf 1400875) (lf 1135012667535654936) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 105014500835336) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 7248052232) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570256915) (lf 3416479) (lf 1044932977064558640) (lf 5570256915)) (node (lf 12685090995) (lf 8855364982673246896156) (lf 12685090995) (lf 12685090995)) (node (lf 7852433491) (lf 909808494965243924) (lf 7852433491) (lf 7852433491)) (node (lf 9224480056519836713138) (lf 107759387836424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143888187405) (lf 1080981569252753494) (lf 8560199075189475590194) (lf 18143888187405)) (node (lf 138001260044443) (lf 864786792409727022) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626206978123) (lf 1004410480989077554) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 7674728317161321299980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 417827) (lf 927820696129224720) (lf 909834884116725828) (lf 417827)) (node (lf 125358554259650) (lf 9298122889031309770816) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990885) (lf 990907379560972370) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 7453367392674450538516) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 882786898073387028) (lf 155653)) (node (lf 1315106069458231330) (lf 79172891050000) (lf 936856481880997956) (lf 1315106069458231330)) (node (lf 6912925767) (lf 1135012667535917120) (lf 6912925767) (lf 6912925767)) (node (lf 1892547) (lf 115455969452114) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3162443) (lf 990899676335603748) (lf 11476885643)) (node (lf 10994736881380117200906) (lf 131948912148504) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 105015977410568) (lf 1695823) (lf 1695823)) (node (lf 68726792429645) (lf 882796790993436680) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161191059) (lf 3441023) (lf 1044936275599491120) (lf 14161191059)) (node (lf 16443138197) (lf 981870487116922908) (lf 16443138197) (lf 16443138197)) (node (lf 64327135158341) (lf 1044916484390510612) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 990900775847247880) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85837127537679366701088780) (lf 13087211616) (lf 8560226096787239862322) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 1080959575597350958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 990896933328093234) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 8117459182130410602508) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1335443) (lf 3227941) (lf 9002956945263654748180) (lf 1335443)) (node (lf 100617059377319) (lf 1134992876326060056) (lf 8560280150977884684358) (lf 100617059377319)) (node (lf 7047094343) (lf 8053850188) (lf 7047094343) (lf 7047094343)) (node (lf 7852564517) (lf 134153237332076) (lf 7852564517) (lf 7852564517))) (node (node (lf 702640716170477700) (lf 3539291) (lf 120953527566372) (lf 702640716170477700)) (node (lf 26941189349415) (lf 119854821228568) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465229) (lf 127558314950664) (lf 5436465229) (lf 5436465229)) (node (lf 16040943823) (lf 103358119936008) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408787) (lf 95662008287256) (lf 107759387836464) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 783718702192640040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 114355585286180) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 115455969345544) (lf 8121147447) (lf 8121147447))) (node (node (lf 6936696433977169445004) (lf 1134986279256260624) (lf 8117450199120411656248) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 864791189114060854) (lf 12953559197) (lf 12953559197)) (node (lf 53332555816989) (lf 990896933999181884) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 9003056020057410568204) (lf 2105583) (lf 2105583)))) (node (node (node (lf 107762072780933) (lf 3260721) (lf 909820588183601188) (lf 107762072780933)) (node (lf 57727112241189) (lf 963865983540641816) (lf 9003002014245277368400) (lf 57727112241189)) (node (lf 50033081294923) (lf 9298239993616737894484) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 81366276538376) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842263877932630150) (lf 3309923) (lf 7674692302657953431590) (lf 7600842263877932630150)) (node (lf 26941189333009) (lf 7084333436405832597532) (lf 26941189333009) (lf 26941189333009)) (node (lf 7584096337) (lf 882782499154460684) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074449) (lf 1044932977064558600) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13745439023113) (lf 837765199141748782) (lf 1098992666072973360) (lf 13745439023113)) (node (lf 1515577) (lf 963862685006004264) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1098983323579875366) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 828739301008506892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1826977) (lf 756683910288834576) (lf 7453367414664683094076) (lf 1826977)) (node (lf 1564855) (lf 8855301948771138011194) (lf 1564855) (lf 1564855)) (node (lf 105180088500219139439820828) (lf 107759388057668) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067521) (lf 828743699055116308) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2751602697) (lf 3350935) (lf 909824986230177828) (lf 2751602697)) (node (lf 57728185999369) (lf 1080966172666970136) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458688581) (lf 107764958093380) (lf 51132458688581) (lf 51132458688581)) (node (lf 1080992019110461608) (lf 93461307228168) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 936836693155233932) (lf 3277173) (lf 9002812842170206535722) (lf 936836693155233932)) (node (lf 11289920813158002606098) (lf 7822284264148849655836) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410953392339) (lf 105013292859412) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 945859281344233480) (lf 7718199347) (lf 7718199347))) (node (node (lf 12550643867) (lf 105564055797824) (lf 8560172053591711318066) (lf 12550643867)) (node (lf 105565532897448) (lf 7822239238048180518958) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120967253) (lf 114354578513968) (lf 8120967253) (lf 8120967253)) (node (lf 9298289549712696230074) (lf 8560090967907697573900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6509830169) (lf 8855274904083629555728) (lf 1044938474891575356) (lf 6509830169)) (node (lf 614467) (lf 105559559340096) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 1044957722653294666) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 7453313349478921994260) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3391773) (lf 9002902902068126203924) (lf 286739)) (node (lf 1368103) (lf 1134986279257047056) (lf 945863681135755332) (lf 1368103)) (node (lf 127008023109831) (lf 113256140750924) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 1044956072647655516) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932939) (lf 3408207) (lf 936857579513495588) (lf 42333143932939)) (node (lf 12550758539) (lf 1080977167783411736) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967755) (lf 108858027065352) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788191944845590604) (lf 1044926379994693640) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14161240211) (lf 756694357259911184) (lf 936852081955274800) (lf 14161240211)) (node (lf 16443220117) (lf 1080949679992864796) (lf 16443220117) (lf 16443220117)) (node (lf 7852499029) (lf 1098983322371915796) (lf 7852499029) (lf 7852499029)) (node (lf 13724936103172250566740) (lf 936859778536783880) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86322065875085) (lf 783705503086870544) (lf 9002956961756329164850) (lf 86322065875085)) (node (lf 68723570860061) (lf 9298113871936450363438) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733373595) (lf 1098983324385181746) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 8117477196528920117260) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1044916484659019796) (lf 1409359877)) (node (lf 127005875314855) (lf 864783491727163416) (lf 8117504252211544850506) (lf 127005875314855)) (node (lf 7047012361) (lf 138546787582028) (lf 7047012361) (lf 7047012361)) (node (lf 16443547845) (lf 76969035268104) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154239499) (lf 3342685) (lf 134148204101668) (lf 3154239499)) (node (lf 25841409253391) (lf 138546787385368) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223439) (lf 134153237331976) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 114354578391048) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295408773) (lf 116553870237720) (lf 990900775847247920) (lf 14295408773)) (node (lf 101717107957927) (lf 9297978760649094119464) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 127550328922148) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 127550597431304) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414155484147122316) (lf 7084252365015470014480) (lf 8117477220718175928376) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 864791192066850870) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718605853) (lf 909834889686761540) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 828743699055018004) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 103358119936036) (lf 4764803079)) (node (lf 31338833174537) (lf 95665565057048) (lf 1044950569519480914) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 1080981566367072342) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 801722100888010760) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 3244397) (lf 8560226090190170095654) (lf 26939175854089)) (node (lf 62125695688721) (lf 8855220867485170778140) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595473) (lf 909804096918732812) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507124957392) (lf 891813885987192840) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 31337759285257) (lf 981880387217866798) (lf 120953527566384) (lf 31337759285257)) (node (lf 31339772715033) (lf 8855392010868080934952) (lf 31339772715033) (lf 31339772715033)) (node (lf 999917328870719638) (lf 882810541734133802) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 990868890009763852) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 7084333429808762830864) (lf 882808888305942588) (lf 1826971)) (node (lf 70922862534705) (lf 954865383637680186) (lf 70922862534705) (lf 70922862534705)) (node (lf 139103053717661) (lf 990900776048754758) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 990873288056373268) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2885787659) (lf 3473729) (lf 936849882931986468) (lf 2885787659)) (node (lf 128105521160359) (lf 927847081589604376) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132458688525) (lf 105012755791880) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925227) (lf 103358119837704) (lf 1925227) (lf 1925227))) (node (node (lf 114359947894924) (lf 3424633) (lf 8117504234619358806058) (lf 114359947894924)) (node (lf 16308953267) (lf 864776898415689756) (lf 16308953267) (lf 16308953267)) (node (lf 133605092909203) (lf 860285395295158292) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 1098981670956531720) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550627467) (lf 116553870311459) (lf 7748524321546269409330) (lf 12550627467)) (node (lf 67623924949035) (lf 837765193303277614) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120868889) (lf 12818677808) (lf 8120868889) (lf 8120868889)) (node (lf 70926889558125) (lf 7453313345080875483148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805813393) (lf 8855301925681393827856) (lf 7748524331441874059332) (lf 10805813393)) (node (lf 1663171) (lf 927847082797678656) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1098989367538212938) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 8560117993903508357140) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 9002920916466635718676) (lf 1204357)) (node (lf 30239724199943) (lf 837755296490422296) (lf 9003002007648207601732) (lf 30239724199943)) (node (lf 1035941177349128326) (lf 116556286296140) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315726437) (lf 120953527591004) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797112474035109892) (lf 3227987) (lf 990902974870536228) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 1080980466318344216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 114355585286152) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 882798990016725000) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190542357) (lf 864780748316999696) (lf 103361341259824) (lf 46731190542357)) (node (lf 134153036513428) (lf 9298239962830412316700) (lf 134153036513428) (lf 134153036513428)) (node (lf 7852433429) (lf 105015306240036) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461525) (lf 111057922768904) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88521223348365) (lf 79169937670160) (lf 1044932977333436466) (lf 88521223348365)) (node (lf 1423205656064114716) (lf 95665565466670) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9224371956933029675210) (lf 945860937456959544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 8117504218126684389388) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 828753594659684388) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 92367030124568) (lf 8560280153176907939914) (lf 8486322024707362447522)) (node (lf 860229) (lf 1080977167783559246) (lf 860229) (lf 860229)) (node (lf 7047274535) (lf 882782497342062600) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3440993) (lf 945847186716229670) (lf 9731956871)) (node (lf 96218744414351) (lf 6420223628153316507676) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412305) (lf 105012755988492) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 7248150536) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838659591) (lf 10939727896) (lf 990902974870536240) (lf 5838659591)) (node (lf 135802102669479) (lf 8855274917277769089064) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 105014500917286) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943))) (node (node (lf 221199) (lf 702640714760290320) (lf 936849884811231288) (lf 221199)) (node (lf 16980091037) (lf 954863184614424630) (lf 16980091037) (lf 16980091037)) (node (lf 68725987057741) (lf 945863680263340100) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023615) (lf 81371108507668) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 114354578391076) (lf 11208351879)) (node (lf 26940786647049) (lf 100060658843672) (lf 1098999263142969436) (lf 26940786647049)) (node (lf 120410416439435) (lf 1135026961187274842) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642281) (lf 891794094777597960) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26940249612297) (lf 3375473) (lf 1098969576329019430) (lf 26940249612297)) (node (lf 62126769446929) (lf 8855256896282189807644) (lf 62126769446929) (lf 62126769446929)) (node (lf 131955422773392) (lf 990868890211549196) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986913395) (lf 990893079265738760) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 95665565229102) (lf 134148204101680) (lf 1269787)) (node (lf 66524816023593) (lf 9298140890235679752232) (lf 66524816023593) (lf 66524816023593)) (node (lf 712789) (lf 990896932791222314) (lf 712789) (lf 712789)) (node (lf 16980599019) (lf 828739301008605196) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627507527822) (lf 783705508053106704) (lf 8560199080687033729084) (lf 8191210140627507527822)) (node (lf 96718788228421268019740704) (lf 1080966172667281466) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135028616763703452) (lf 1098987168514957382) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050817) (lf 7231925398996240449556) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 5033517067) (lf 3178821) (lf 882808885621522468) (lf 5033517067)) (node (lf 127555698237606) (lf 105559559241752) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535388872717) (lf 81370235961352) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 114354578292744) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3219847) (lf 1098971775352274986) (lf 3422724115)) (node (lf 133602945163411) (lf 85768350040092) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 882786897200971796) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 945863679390810120) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 1080977171206242382) (lf 7674755359649806499890) (lf 1286173)) (node (lf 138001394393259) (lf 837765196256067630) (lf 138001394393259) (lf 138001394393259)) (node (lf 991257) (lf 860290894866645042) (lf 991257) (lf 991257)) (node (lf 68727329235005) (lf 846753703007846412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 303139) (lf 79171280273424) (lf 7674755369545411149892) (lf 303139)) (node (lf 5167947781) (lf 9298113881832055013440) (lf 5167947781) (lf 5167947781)) (node (lf 106994141370981130044981282) (lf 1044957723055947856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 8117414150532183326740) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 9002947938064399990804) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 981870486713761816) (lf 8117504250012521594950) (lf 88858040197222780681601030)) (node (lf 581701) (lf 119853210615884) (lf 581701) (lf 581701)) (node (lf 7852630117) (lf 127550597431391) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321394720901) (lf 3359067) (lf 1044949469739221028) (lf 86321394720901)) (node (lf 1392780) (lf 1080981565829988376) (lf 1392780) (lf 1392780)) (node (lf 8781650092566125297806) (lf 120952655151112) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 93465736462344) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981046450943836164) (lf 1134996725959720976) (lf 936856480001851440) (lf 10182981046450943836164)) (node (lf 31339772796951) (lf 783718699239850024) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135043605) (lf 107758515421220) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 1044949469739221000) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 103914386137229) (lf 981863889643962384) (lf 9002857885863061717048) (lf 103914386137229)) (node (lf 16980091067) (lf 1135002771931463726) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 1098983324787834936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 8560280119092047478796) (lf 909407) (lf 909407)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 1044926379994693668) (lf 4630814725)) (node (lf 1384489) (lf 864786790262095896) (lf 1098989367538319434) (lf 1384489)) (node (lf 663561) (lf 1080980466318442580) (lf 663561) (lf 663561)) (node (lf 16040927463) (lf 990868890009567240) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706443) (lf 3539297) (lf 1098969576328527910) (lf 13892706443)) (node (lf 1071961176664260750) (lf 756690505747988508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436448785) (lf 105012756086796) (lf 5436448785) (lf 5436448785)) (node (lf 111225344864161882050265136) (lf 909824986230177800) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12282159239) (lf 927831143905607708) (lf 945870276460675120) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 8855301938875533361192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 945860936248999974) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131113) (lf 8559955859918876213260) (lf 8121131113) (lf 8121131113))) (node (node (lf 1319067) (lf 756683907336044560) (lf 990893080339775544) (lf 1319067)) (node (lf 516151) (lf 1135007169977974838) (lf 516151) (lf 516151)) (node (lf 51132995575837) (lf 1044942878508122180) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105473) (lf 8560036929110215540756) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 7248150564) (lf 13356032135)) (node (lf 57727112224777) (lf 1135007169977434136) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173196812426) (lf 1135039055815180400) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789404841) (lf 1044916484389896200) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 990885382684278826) (lf 82209907429036952849072136)) (node (lf 11216124835161333628944) (lf 837755299040804892) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102157552558725185994768402) (lf 105012756578316) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896979) (lf 882808885621522440) (lf 7986896979) (lf 7986896979))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 7453367409167124955186) (lf 6107389979)) (node (lf 11511308769138242289688) (lf 1080956277599633448) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 991319) (lf 105015708942384) (lf 991319) (lf 991319)) (node (lf 16846315707) (lf 990868890009862156) (lf 16846315707) (lf 16846315707))) (node (node (lf 4362346525) (lf 8855256889685120040976) (lf 8560226102284798001212) (lf 4362346525)) (node (lf 1153027620231151776) (lf 9298239979323086733370) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778327) (lf 990902981514461258) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 8560090972305744085012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476770955) (lf 3342661) (lf 103361341259812) (lf 11476770955)) (node (lf 32438747488267) (lf 113254932774936) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625468997) (lf 122606686879752) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 134148203511816) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3539325) (lf 1098976173398310960) (lf 5570453523)) (node (lf 12416606357) (lf 954848889352650780) (lf 12416606357) (lf 12416606357)) (node (lf 5704933397) (lf 936853735786283028) (lf 5704933397) (lf 5704933397)) (node (lf 2007157) (lf 1098986069003108360) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477269) (lf 117658683899990) (lf 909824988512075826) (lf 33537319477269)) (node (lf 7010609527555859234970) (lf 8855301942174068244526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398212635) (lf 891817741525762098) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 8117450174931155845132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368227) (lf 963849491537641488) (lf 9002920942854914785348) (lf 1368227)) (node (lf 116561454579844) (lf 981890279936835648) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876163) (lf 990907373118521426) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 7674728321559367811092) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 9002893894868871446548) (lf 90119)) (node (lf 10773348921001831055364) (lf 1134986279256850448) (lf 9002947964452679057476) (lf 10773348921001831055364)) (node (lf 5839052807) (lf 1080969471739166784) (lf 5839052807) (lf 5839052807)) (node (lf 1892515) (lf 1098993770618060882) (lf 1892515) (lf 1892515))) (node (node (lf 13624369291) (lf 3260747) (lf 1044942872669356068) (lf 13624369291)) (node (lf 12550791339) (lf 8053686296) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465358) (lf 107764957872136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 936839987327189000) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12013723795) (lf 3473791) (lf 101162317971504) (lf 12013723795)) (node (lf 12685090965) (lf 8855419025868775440412) (lf 12685090965) (lf 12685090965)) (node (lf 46734814781461) (lf 1044957719029415956) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681428) (lf 1044943972181000200) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 85837127663781805736280084) (lf 131952335061104) (lf 9002947954557074407474) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 927837187193028654) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 1044940128856637490) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 8560181039900245147660) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 8560280123490093989908) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 783718697226534936) (lf 990900776921169990) (lf 96218610196615)) (node (lf 5436399625) (lf 138546787385420) (lf 5436399625) (lf 5436399625)) (node (lf 6778560549) (lf 134148204101727) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3178845) (lf 1098999263142838308) (lf 1171471)) (node (lf 26941189349391) (lf 1135026961187029016) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 12818677768) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 107756703318024) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312389) (lf 105557411520536) (lf 1098986069003108400) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 9297942731852075089960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 115461539381284) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 1044956066809085960) (lf 7986896951) (lf 7986896951))) (node (node (lf 8117288054694580748428) (lf 6198808649475800924176) (lf 882806689282687032) (lf 8117288054694580748428)) (node (lf 16980123837) (lf 7822284278442500816950) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605909) (lf 105015977803836) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 1098955282677858316) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3162419) (lf 936842186350477348) (lf 1105927)) (node (lf 31339370061863) (lf 981880382318559256) (lf 9003056057440805912656) (lf 31339370061863)) (node (lf 58829040082955) (lf 1080981565830070358) (lf 58829040082955) (lf 58829040082955)) (node (lf 16040911015) (lf 747678904554258440) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3342691) (lf 7674728331454972461094) (lf 1187857)) (node (lf 62125695688745) (lf 783712102170083356) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510223377) (lf 891817738975625228) (lf 6510223377) (lf 6510223377)) (node (lf 141303419314385) (lf 97863783038984) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910037) (lf 864786796906020910) (lf 1044950569250865200) (lf 1677910037)) (node (lf 35737953558569) (lf 92365419806760) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164759) (lf 105014769352746) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 882782497342259212) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 9297915697060171284496) (lf 7674728343549600366652) (lf 1269911)) (node (lf 1564847) (lf 864793391090106426) (lf 1564847) (lf 1564847)) (node (lf 139103053766869) (lf 1098986074036666436) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034801) (lf 882786895388868628) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2751668233) (lf 3375425) (lf 936846584397053988) (lf 2751668233)) (node (lf 89464347826477860678582308) (lf 102262634922008) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 59928551710789) (lf 115461539487826) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542568) (lf 3221520392) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114358941237388) (lf 3309941) (lf 7674692304856976687146) (lf 114358941237388)) (node (lf 11289920815357025861650) (lf 8043645193033766928412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 133605092925651) (lf 860278798225293332) (lf 133605092925651) (lf 133605092925651)) (node (lf 111830139851395719213236274) (lf 990895278289027080) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14698127515) (lf 105561169854499) (lf 882803390747803698) (lf 14698127515)) (node (lf 1531963) (lf 819750796135940142) (lf 1531963) (lf 1531963)) (node (lf 6510256153) (lf 115461539381296) (lf 6510256153) (lf 6510256153)) (node (lf 2072701) (lf 801717706734059532) (lf 2072701) (lf 2072701))) (node (node (lf 4362346513) (lf 864770298393133072) (lf 9003056046445689634876) (lf 4362346513)) (node (lf 680003) (lf 1080969471202000960) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 111063493083210) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 7674674278363839266836) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 8117477200926966628372) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 756690501989793816) (lf 9002956971651933814852) (lf 56628003282983)) (node (lf 118211393151111) (lf 1080977167783411788) (lf 118211393151111) (lf 118211393151111)) (node (lf 1597603) (lf 1044956066809110620) (lf 1597603) (lf 1597603))) (node (node (lf 42333143965709) (lf 3457359) (lf 990900775847247908) (lf 42333143965709)) (node (lf 15772115115) (lf 113257751363608) (lf 15772115115) (lf 15772115115)) (node (lf 114912858300559) (lf 122608834625544) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314358860) (lf 91266713174024) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14161436819) (lf 783705504496336912) (lf 945859281344233520) (lf 14161436819)) (node (lf 103366442500244) (lf 85769960816668) (lf 103366442500244) (lf 103366442500244)) (node (lf 6241820693) (lf 105014500835364) (lf 6241820693) (lf 6241820693)) (node (lf 139104664576213) (lf 945866977925742600) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230805) (lf 819734300642705424) (lf 8560280139982768406578) (lf 121506572230805)) (node (lf 68723839311901) (lf 963865984212058158) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003407855819) (lf 1098976173398679602) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606779068) (lf 8560199054298754662412) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 9003056024455457079316) (lf 2483101701)) (node (lf 100617059360903) (lf 92364077334552) (lf 8560226109981379395658) (lf 100617059360903)) (node (lf 663621) (lf 954876377143345230) (lf 663621) (lf 663621)) (node (lf 134155989721284) (lf 801717702841434120) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 3154239495) (lf 3318163) (lf 828753594659766310) (lf 3154239495)) (node (lf 61026049810471) (lf 131949449314328) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 134148203995144) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 115454224236552) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 10939531288) (lf 1044943972181000240) (lf 954848892909928580)) (node (lf 101717107957911) (lf 7084387486198430908456) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206549) (lf 12818677796) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880279) (lf 1099005860212703240) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414157133615890572) (lf 702640711807500304) (lf 8560199078488010473528) (lf 8117414157133615890572)) (node (lf 1548445) (lf 100062001201206) (lf 1548445) (lf 1548445)) (node (lf 53332555767885) (lf 909834883244310596) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056415) (lf 882786895388770324) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617434119) (lf 3326259) (lf 107756703318052) (lf 2617434119)) (node (lf 57728185999399) (lf 1135002771930857496) (lf 9003056058540317540434) (lf 57728185999399)) (node (lf 99740291233316286277107722) (lf 1135024762164019286) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9076870068535266164902) (lf 828743699054886920) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175837705) (lf 3309933) (lf 8560235097389424853030) (lf 26939175837705)) (node (lf 35737416572945) (lf 783712105122873372) (lf 35737416572945) (lf 35737416572945)) (node (lf 16107839694) (lf 936825694683004940) (lf 16107839694) (lf 16107839694)) (node (lf 140753663541456) (lf 909828284765110280) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1677893641) (lf 95668451147822) (lf 1098999263142838320) (lf 1677893641)) (node (lf 66524279136297) (lf 9298113868637915480104) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951382) (lf 882798991828877354) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332411) (lf 1044912086343516172) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237135) (lf 783705505100316688) (lf 8560181066288524214332) (lf 1237135)) (node (lf 96716463925156082222497824) (lf 9298113878533520130106) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 138553297944788) (lf 1044943978019749958) (lf 138553297944788) (lf 138553297944788)) (node (lf 8657969217) (lf 1044916484390125588) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 5033271307) (lf 3506497) (lf 990893079265738788) (lf 5033271307)) (node (lf 12349415590) (lf 954868679756480536) (lf 12349415590) (lf 12349415590)) (node (lf 59928551710733) (lf 76972189384712) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 107756703219720) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 3449251) (lf 8560235099588448108586) (lf 1204243)) (node (lf 12550824083) (lf 9298023790048298139676) (lf 12550824083) (lf 12550824083)) (node (lf 8929188018558074372242) (lf 860288693830090772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 891820483057057800) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698111115) (lf 117653516156963) (lf 8117459203021131530290) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 7822257252446690033710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 991329) (lf 134153237332016) (lf 991329) (lf 991329)) (node (lf 70926889492541) (lf 7674674273965792755724) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12953329821) (lf 864770301345923088) (lf 8117459212916736180292) (lf 12953329821)) (node (lf 1728707) (lf 927847084408291392) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 945870277333106768) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 828743702544842772) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 8117504222524730900500) (lf 1335429)) (node (lf 56628540203047) (lf 864776894657298456) (lf 1044942872938086468) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 1135023662652096588) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 1098999268176199772) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720907) (lf 3277139) (lf 1044946171204288548) (lf 86321394720907)) (node (lf 12684976269) (lf 116556286296088) (lf 12684976269) (lf 12684976269)) (node (lf 113813078204559) (lf 115461539381256) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 891806189405683720) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182728842672787832836) (lf 927831143100301328) (lf 1098981670956531760) (lf 10182728842672787832836)) (node (lf 134153036562580) (lf 1134992876326813724) (lf 134153036562580) (lf 134153036562580)) (node (lf 64327672045637) (lf 105015708942372) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549861) (lf 1098989367538040840) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682645) (lf 927820693310210064) (lf 9003056040948131495986) (lf 121506840682645)) (node (lf 12953559227) (lf 1135002771931267118) (lf 12953559227) (lf 12953559227)) (node (lf 8191345281055680184474) (lf 990896933730746424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 8560226075896518934540) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 882796790993436708) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 1134999473395925016) (lf 990902975944425546) (lf 8486285992611741450374)) (node (lf 565257) (lf 113257751511118) (lf 565257) (lf 565257)) (node (lf 7449927719) (lf 891789696731021320) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 3473761) (lf 990883183661023270) (lf 11745239183)) (node (lf 131403384971431) (lf 6715371533333206204444) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 76972189581324) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 134148203610120) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838921751) (lf 8053612568) (lf 1044946171204288560) (lf 5838921751)) (node (lf 100617327796375) (lf 864783492532666408) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 860285396503117862) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 188431) (lf 6420223621556246741008) (lf 9002947957855609290808) (lf 188431)) (node (lf 1564735) (lf 9298113876334496874550) (lf 1564735) (lf 1564735)) (node (lf 53332555702301) (lf 990899682979577924) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958111) (lf 1098959680723779604) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 115454224236580) (lf 13355835527)) (node (lf 57727649128485) (lf 954863182198259736) (lf 1099005860212736104) (lf 57727649128485)) (node (lf 1053962173398212802) (lf 131949449314400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584161833) (lf 909808493555515400) (lf 7584161833) (lf 7584161833))) (node (node (lf 44533509398537) (lf 3457393) (lf 882798990016774186) (lf 44533509398537)) (node (lf 11215908654132681310224) (lf 819740902141902876) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16107839632) (lf 1044940126306500620) (lf 16107839632) (lf 16107839632)) (node (lf 8255348851) (lf 1044936275599491080) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946378251) (lf 1135002774548742190) (lf 7231952437086679138354) (lf 1946378251)) (node (lf 66524816023577) (lf 1080956277062631464) (lf 66524816023577) (lf 66524816023577)) (node (lf 794711) (lf 105014769844266) (lf 794711) (lf 794711)) (node (lf 16980599003) (lf 882782497342357516) (lf 16980599003) (lf 16980599003))) (node (node (lf 1318945) (lf 9297942718657935556624) (lf 909830486070214716) (lf 1318945)) (node (lf 106115557171361) (lf 102262635233338) (lf 106115557171361) (lf 106115557171361)) (node (lf 138553297895580) (lf 936859779543466058) (lf 138553297895580) (lf 138553297895580)) (node (lf 17248952513) (lf 7305712375291212873748) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 80396297311661228071944203) (lf 3227973) (lf 909830483788398628) (lf 80396297311661228071944203)) (node (lf 127555698237606) (lf 1080969471201902616) (lf 127555698237606) (lf 127555698237606)) (node (lf 59929625501773) (lf 12818087944) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943787) (lf 120952453365768) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3375485) (lf 882803388063301680) (lf 5570207763)) (node (lf 133603213598867) (lf 85769960652828) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820755) (lf 891817739512496148) (lf 6241820755) (lf 6241820755)) (node (lf 16846315699) (lf 990899676335603720) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944730714125) (lf 1135020366734786638) (lf 7748542335944778924082) (lf 15944730714125)) (node (lf 102816351084699) (lf 864786791067549742) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 882810542271004722) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 7305793435686459179020) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 319523) (lf 1080943082922934288) (lf 8117477227315245695044) (lf 319523)) (node (lf 97926681115943859833552900) (lf 963875879816708160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 114356457824336) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 8560136008302017871892) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 8117513229723985657876) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 85768349646872) (lf 8560226107782356140102) (lf 88859811120685952419553314)) (node (lf 7047012421) (lf 1080983764853276748) (lf 7047012421) (lf 7047012421)) (node (lf 7315693637) (lf 127558314983528) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731940485) (lf 3391835) (lf 114356457701412) (lf 9731940485)) (node (lf 12617859212) (lf 117655797940248) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092566125265038) (lf 127550328659976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1098971775351734280) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046451145187332) (lf 92369915805720) (lf 945863679390810160) (lf 10182981046451145187332)) (node (lf 30239992635415) (lf 7822203205952626606120) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 108864469516324) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 114356457701384) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 79171279847440) (lf 7305793459875714990136) (lf 121506572181645)) (node (lf 12685107357) (lf 7084387493895012302902) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 882810542942093372) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 990868891083964428) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 91266713174052) (lf 10000375941)) (node (lf 26940786663461) (lf 95662612267032) (lf 8560235120479169036368) (lf 26940786663461)) (node (lf 7047094281) (lf 116556286394452) (lf 7047094281) (lf 7047094281)) (node (lf 16577798375) (lf 1044912086343319560) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 3162467) (lf 7231925408891845099558) (lf 11745222791)) (node (lf 1071961176664227982) (lf 8855193845887406506012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 860285394758287372) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991998988336) (lf 936846584397053960) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14429642887) (lf 864783498371137576) (lf 990906273405468720) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 864783495485456424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 990896932522786854) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 666609717912698892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319063) (lf 7822176171160722800656) (lf 1044936275868319800) (lf 1319063)) (node (lf 516143) (lf 864793388137316410) (lf 516143) (lf 516143)) (node (lf 68725718556701) (lf 1044942872669577284) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 747678909252026388) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 891803995751956615) (lf 3506491) (lf 134148203610148) (lf 891803995751956615)) (node (lf 31339370061833) (lf 864793387331960856) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388921925) (lf 105012756471820) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 81371108376584) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114908697059469) (lf 3424627) (lf 93465736511530) (lf 114908697059469)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 76973062479884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 891816085010481160) (lf 7986896947) (lf 7986896947))) (node (node (lf 85232590957988797898440714) (lf 927843788759089210) (lf 7674728338052042227762) (lf 85232590957988797898440714)) (node (lf 12953526455) (lf 9298239969427482083368) (lf 12953526455) (lf 12953526455)) (node (lf 712729) (lf 105015977410608) (lf 712729) (lf 712729)) (node (lf 16846250203) (lf 1044912086343614476) (lf 16846250203) (lf 16846250203))) (node (node (lf 6509830173) (lf 819734305072136208) (lf 936852083834486844) (lf 6509830173)) (node (lf 1153027620231119008) (lf 1135009369001230394) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 778319) (lf 990902975072010314) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 9002812830075578630164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 3162439) (lf 891820483057057828) (lf 13624254603)) (node (lf 10994520702000933650442) (lf 116553870311448) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132458639373) (lf 12818186248) (lf 51132458639373) (lf 51132458639373)) (node (lf 1126030764498567338) (lf 91262686642184) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10134659219) (lf 3359103) (lf 882806686598234160) (lf 10134659219)) (node (lf 16443187379) (lf 9298113862040845713436) (lf 16443187379) (lf 16443187379)) (node (lf 51132995625029) (lf 936830092729516052) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867123) (lf 909835981346619400) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 33537050976269) (lf 1080983768276009050) (lf 9002920932959310135346) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 864786794020339758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626072694859) (lf 909832140035276850) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 8560172032700990390284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1400995) (lf 963849493148254224) (lf 7748569367438147846212) (lf 1400995)) (node (lf 125357547602052) (lf 9298140903429819285568) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876131) (lf 1044950575089516626) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 7748515297854340235284) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155655) (lf 3277083) (lf 8560181044298291658772) (lf 155655)) (node (lf 10773348921001831055364) (lf 1080943083460100112) (lf 8117513256112264724548) (lf 10773348921001831055364)) (node (lf 56630687883271) (lf 9298239982621621616704) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990891) (lf 1098993765584724050) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3293515) (lf 107759387836452) (lf 13624500363)) (node (lf 11745452171) (lf 138546787221528) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929432590) (lf 107758515421192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144652) (lf 945847186716147720) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14161207443) (lf 3506559) (lf 1098979471933243440) (lf 14161207443)) (node (lf 16443220153) (lf 981870488727535644) (lf 16443220153) (lf 16443220153)) (node (lf 64327135158293) (lf 105013293449236) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 108858899480584) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85837127663781805736280076) (lf 702640708586242064) (lf 8117513246216660074546) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 8855392014166615818286) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733439131) (lf 105015306715186) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 891789699281633292) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1089541) (lf 3309861) (lf 990873289130475540) (lf 1089541)) (node (lf 127005338443943) (lf 819747494782369816) (lf 1044943972449714246) (lf 127005338443943)) (node (lf 860231) (lf 131949449314380) (lf 860231) (lf 860231)) (node (lf 16443580645) (lf 666609712007053320) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154255887) (lf 3244381) (lf 127550597431332) (lf 3154255887)) (node (lf 26941189316623) (lf 131948912312344) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 7248535560) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 108856349163528) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108525670533) (lf 105564055535640) (lf 936857579513495600) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 7084369471799921393704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 120959097602084) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986798679) (lf 120953527566344) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117414157133615939732) (lf 6420169578360718196752) (lf 7674737348549831868472) (lf 8117414157133615939732)) (node (lf 12953559197) (lf 864791190456238134) (lf 12953559197) (lf 12953559197)) (node (lf 68725718605901) (lf 891820491177246788) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105535) (lf 747678904554389524) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1543577607) (lf 3195187) (lf 97859890708516) (lf 1543577607)) (node (lf 26940786663433) (lf 95663954444312) (lf 1098992666073202768) (lf 26940786663433)) (node (lf 99740291233317385855918146) (lf 117655798022230) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781959) (lf 765693303332175880) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 3211625) (lf 8560172046994641551398) (lf 9346855575561)) (node (lf 35737416622097) (lf 7822203199355556839452) (lf 35737416622097) (lf 35737416622097)) (node (lf 7583965201) (lf 891789698409218060) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 1098976173398310920) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 18143619751945) (lf 864786790463569966) (lf 1098993765584617520) (lf 18143619751945)) (node (lf 35737953558553) (lf 1080956277062467624) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 860285396771553322) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 909804095509135372) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269903) (lf 6715398548333900709904) (lf 8117450201319434911804) (lf 1269903)) (node (lf 1581121) (lf 102261024456762) (lf 1581121) (lf 1581121)) (node (lf 121510733455517) (lf 1098986069003329604) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034785) (lf 891794094777827348) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 79790579942186610048679940) (lf 3408193) (lf 1044932977064558628) (lf 79790579942186610048679940)) (node (lf 89464347826474012186542088) (lf 1135009369000722456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 42336231399437) (lf 127556167467103) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033582760) (lf 97859890610184) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 936836693155233932) (lf 3342709) (lf 8560172049193664806954) (lf 936836693155233932)) (node (lf 12550856883) (lf 864776896805077020) (lf 12550856883) (lf 12550856883)) (node (lf 118211795902611) (lf 860280997248581652) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 1044938474622779400) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 105564055994432) (lf 9002893911361545863218) (lf 12550627475)) (node (lf 33539064487979) (lf 8855256906177794457646) (lf 33539064487979) (lf 33539064487979)) (node (lf 991317) (lf 120959097602096) (lf 991317) (lf 991317)) (node (lf 68727732084845) (lf 9002812825677532119052) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6509830161) (lf 7896071233846752313360) (lf 7453376426261984362564) (lf 6509830161)) (node (lf 1614019) (lf 105561169952832) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 111057922941002) (lf 843877) (lf 843877)) (node (lf 3408135) (lf 7748461254658811691028) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 8560199058696801173524) (lf 1106053)) (node (lf 30239321546759) (lf 783712100156669976) (lf 8560280149878373056580) (lf 30239321546759)) (node (lf 1035945575865442498) (lf 113257751363660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8929278100447367282850) (lf 1044957723861254236) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887580933094851559428) (lf 3490127) (lf 1044943972181000228) (lf 9887580933094851559428)) (node (lf 15771984011) (lf 963886874261880856) (lf 15771984011) (lf 15771984011)) (node (lf 131405666967751) (lf 111063492804616) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1098969576328445960) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 819744752043212816) (lf 990895278289027120) (lf 7748434236364146507923)) (node (lf 134153036562610) (lf 1134992876326617116) (lf 134153036562610) (lf 134153036562610)) (node (lf 7852433477) (lf 105014769303588) (lf 7852433477) (lf 7852433477)) (node (lf 16980549875) (lf 990902974870536200) (lf 16980549875) (lf 16980549875))) (node (node (lf 121506572230797) (lf 837748699420622864) (lf 990889781804892210) (lf 121506572230797)) (node (lf 1423172670715281436) (lf 963865985822670894) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 120410684874907) (lf 882810542673657912) (lf 120410684874907) (lf 120410684874907)) (node (lf 1139548161054572732) (lf 909804097791148044) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 1098959680724369428) (lf 4630585349)) (node (lf 127005875364007) (lf 92365419511832) (lf 936859780415881290) (lf 127005875364007)) (node (lf 7047094341) (lf 963883576398102606) (lf 7047094341) (lf 7047094341)) (node (lf 1892455) (lf 828739301008310280) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 3375457) (lf 882796790993518630) (lf 5301985295)) (node (lf 91277957943850287122169894) (lf 1135039055815114776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465169) (lf 860268902083624972) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946225) (lf 120952453464072) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 13087014936) (lf 108858899480624) (lf 1237015)) (node (lf 135802102669491) (lf 7822257249148155150376) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 134153237332004) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 134148204101640) (lf 16577880247) (lf 16577880247))) (node (node (lf 270351) (lf 702640713149677584) (lf 909828287046959160) (lf 270351)) (node (lf 2072765) (lf 100063611813942) (lf 2072765) (lf 2072765)) (node (lf 68725987057749) (lf 936856481008582724) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 936830091722522644) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 108856349163556) (lf 4765048839)) (node (lf 57727112241161) (lf 837769590141796376) (lf 1044956067077619804) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 119854821277786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 846758097832804360) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 3342701) (lf 8560280133385698639910) (lf 44531361882121)) (node (lf 62126769446953) (lf 9297942725255005323292) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027440272) (lf 945860934504169484) (lf 14027440272) (lf 14027440272)) (node (lf 140753663492304) (lf 936849882931986440) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 3825410069) (lf 95665565057059) (lf 127550597431344) (lf 3825410069)) (node (lf 66524279136281) (lf 963862685677174824) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108007568553853078) (lf 909832139498405930) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 76973061996556) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564823) (lf 783705506442493968) (lf 7674755365147364638780) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 963872582892437562) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 121510666338460) (lf 1044943972181205062) (lf 121510666338460) (lf 121510666338460)) (node (lf 8657838145) (lf 81371108605972) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2885804043) (lf 3522881) (lf 1044936275599491108) (lf 2885804043)) (node (lf 127555698237606) (lf 963875879145439256) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132727140421) (lf 81368088477704) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742763) (lf 108856349065224) (lf 7315742763) (lf 7315742763))) (node (node (lf 1543675923) (lf 3539321) (lf 8560280135584721895466) (lf 1543675923)) (node (lf 16308986035) (lf 954848888547278876) (lf 16308986035) (lf 16308986035)) (node (lf 8929206032956583854226) (lf 860290892853379092) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 909834881834975240) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698373275) (lf 981897979403911246) (lf 8560181060790966075442) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 837765194645454894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794649) (lf 134148203995184) (lf 794649) (lf 794649)) (node (lf 68727329366109) (lf 8117396131735627300876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12953329809) (lf 9298023783451228373008) (lf 8560181070686570725444) (lf 12953329809)) (node (lf 1613893) (lf 954868680561950784) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 990906273606893648) (lf 942183) (lf 942183)) (node (lf 3457291) (lf 7231970434992514236436) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 8560226080294565445652) (lf 1138823)) (node (lf 56628003266567) (lf 85767007469592) (lf 9003056050843736145988) (lf 56628003266567)) (node (lf 8486466157489704943750) (lf 117654187327564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 1098999263142862940) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940491) (lf 3293523) (lf 111057922768932) (lf 9731940491)) (node (lf 12617859212) (lf 1135023662652096536) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092566125297862) (lf 115455096930312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 909820588183601160) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981046451145187346) (lf 89619862126608) (lf 891820483057057840) (lf 10182981046451145187346)) (node (lf 1499191) (lf 6862972514117985091624) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 105015977410596) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549845) (lf 945870276460675080) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682637) (lf 954842291477086224) (lf 1098976173398786098) (lf 121506840682637)) (node (lf 1548475) (lf 1080959576134516782) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675162) (lf 1044940129259290680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 936825695555420172) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 936839987327189028) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 819750793317302296) (lf 1044946171472969802) (lf 8486322021408760414342)) (node (lf 7046995977) (lf 1080977168320561230) (lf 7046995977) (lf 7046995977)) (node (lf 7986798631) (lf 909804095508938760) (lf 7986798631) (lf 7986798631))) (node (node (lf 13892722831) (lf 3490145) (lf 1044926379994775590) (lf 13892722831)) (node (lf 855780147877691534) (lf 7084306414808068325404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 860278797688422412) (lf 6510223437) (lf 6510223437)) (node (lf 62129454063665) (lf 882803388063301640) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 13087211544) (lf 111057922768944) (lf 12282159251)) (node (lf 135801968418983) (lf 7822284270745919422504) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 882810541465698342) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1112522164304265398) (lf 7453151215494289850380) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 778255) (lf 6862945479326081286160) (lf 945857084065988664) (lf 778255)) (node (lf 532543) (lf 1080963973644025910) (lf 532543) (lf 532543)) (node (lf 68725987057693) (lf 990899676537126980) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 747678905225494548) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 120952453464100) (lf 11208417415)) (node (lf 31338833158153) (lf 100062001020952) (lf 31338833158153) (lf 31338833158153)) (node (lf 981897982089117834) (lf 1135039055815114848) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032745) (lf 936830091722391560) (lf 8121032745) (lf 8121032745))) (node (node (lf 82209907356971112272592904) (lf 3482023) (lf 909820588183650346) (lf 82209907356971112272592904)) (node (lf 11216124835161333678120) (lf 9297978754052024352796) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1728595) (lf 1044912086343999500) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 101162317971464) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959660571) (lf 927841589735833654) (lf 7674692309255023198258) (lf 3959660571)) (node (lf 66524279021593) (lf 92367030583336) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967255) (lf 1098983323848310826) (lf 8120967255) (lf 8120967255)) (node (lf 16980598971) (lf 909804095509233676) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830105) (lf 7084369458605781860368) (lf 7748569363040101335100) (lf 2214830105)) (node (lf 869299194305118368) (lf 1135009369001033786) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 794719) (lf 945866985240674378) (lf 794719) (lf 794719)) (node (lf 141304157569216) (lf 7453286327881157722132) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 9597722763) (lf 3260741) (lf 936852081955274788) (lf 9597722763)) (node (lf 15570763945) (lf 105561169854488) (lf 15570763945) (lf 15570763945)) (node (lf 51132727140365) (lf 6375637000) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250187) (lf 127550328438792) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422773267) (lf 3391869) (lf 936846584397054000) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 1134992876326453276) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933445) (lf 909832138022010900) (lf 5704933445) (lf 5704933445)) (node (lf 16309182643) (lf 1044942872669356040) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537051025429) (lf 117658683703382) (lf 8117477217419641045042) (lf 33537051025429)) (node (lf 138001260109995) (lf 7822284274044454305838) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398278219) (lf 882803389875388466) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 7453367388276404027404) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 352291) (lf 927820694518611984) (lf 8560199085085080240196) (lf 352291)) (node (lf 125908377182341) (lf 963875881427320896) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 1098992666073096272) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 7305793440084505690132) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 8560235087493820203028) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1080949679992307736) (lf 9002947965552190685254) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 1135026961187029068) (lf 4765294601) (lf 4765294601)) (node (lf 7315693605) (lf 1099005865245966440) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537279629) (lf 3473755) (lf 1044950569250865188) (lf 10537279629)) (node (lf 1540236) (lf 1135024762163740696) (lf 1540236) (lf 1540236)) (node (lf 8781650092016033906830) (lf 127556167467016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 97859890708488) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312403) (lf 95660598911000) (lf 990899676335603760) (lf 10537312403)) (node (lf 65424633258023) (lf 783718700582027304) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 111063492804644) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147507) (lf 1098992666072973320) (lf 8121147507) (lf 8121147507))) (node (node (lf 121508719730837) (lf 1080943082922508304) (lf 7453367412465659838520) (lf 121508719730837)) (node (lf 16980091067) (lf 7822257256844736544822) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817037) (lf 882808887433527356) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105595) (lf 9003001976861882023948) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221601413) (lf 3211569) (lf 93461709930532) (lf 13221601413)) (node (lf 31338833174565) (lf 927837185984806936) (lf 8560280156475442823248) (lf 31338833174565)) (node (lf 860169) (lf 1135023662652194900) (lf 860169) (lf 860169)) (node (lf 15638257863) (lf 76973061799944) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706439) (lf 3228003) (lf 9002812839971183280166) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 756690507358601244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 860288693293219852) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279995991730552880) (lf 945853783786012680) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429905047) (lf 963862690173468712) (lf 1044949469739221040) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 9298023796645367906344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151175) (lf 1044940128051331110) (lf 5839151175) (lf 5839151175)) (node (lf 8121131065) (lf 9002677717688710758412) (lf 8121131065) (lf 8121131065))) (node (node (lf 1319055) (lf 756683908678221840) (lf 1098979471933669432) (lf 1319055)) (node (lf 1581247) (lf 7822284280641524072506) (lf 1581247) (lf 1581247)) (node (lf 68725718491165) (lf 1044957722250641476) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 6789167512429386874900) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1677795335) (lf 3522875) (lf 882803388063301668) (lf 1677795335)) (node (lf 57728186064937) (lf 102259682131992) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162635) (lf 105013293342740) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957033582820) (lf 1098959680723648520) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 114909770817677) (lf 3178869) (lf 1098971775351783466) (lf 114909770817677)) (node (lf 63225878470707) (lf 837755300651417628) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 1098983321835044876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 909830483788398600) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537361555) (lf 102265520914490) (lf 7748515314347014651954) (lf 10537361555)) (node (lf 12416639145) (lf 1134999473396580392) (lf 12416639145) (lf 12416639145)) (node (lf 8120885273) (lf 107764957872176) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 76973062094860) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214797329) (lf 7084387473004291375120) (lf 8560280145480326545468) (lf 2214797329)) (node (lf 565315) (lf 927847081589702720) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 1044946171204288575) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 7231952420594004721684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476787339) (lf 3293511) (lf 909834881834975268) (lf 11476787339)) (node (lf 10994736881380318601250) (lf 117653516156952) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928551661581) (lf 105015306240008) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 828753594659684360) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403094675) (lf 3383707) (lf 936849882931986480) (lf 10403094675)) (node (lf 12685041813) (lf 963856088607408156) (lf 12685041813) (lf 12685041813)) (node (lf 64327672045651) (lf 945860935041040404) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 936857579513495560) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51129237020685) (lf 131952334995552) (lf 7748569357542543196210) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 9298023799943902789678) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 936853737799548978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 882782500026875916) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 981863891657768976) (lf 8117504248913009967172) (lf 1466531)) (node (lf 1026937276495052932) (lf 1080969471202164800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 1044950569250971730) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 8117450179329202356244) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p30651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177c2cc526f87d649ba306c3e926c10076306801ca63b07b498e529d8bc24a72441c3c311054db601f927e8d1307ec34450438082410a15dc231046e191415d4815902a06e2417c8ed105d21464768850a6d74a2c17153698d421b229b3c28506f54d960f683daa6c7200c472536180b6192c20b535f817a02e4012526982d649a29aec4f90a26143c7fe535b878a02d4367535982ae0612408c87110214d5e320866494a31a7434d860e91d723b44754a2794a24d5c5158349144d4d5e1aa834f164d29461ab834d06a629429aac6410cc14836232847f1f212ca680284fb24190d165948344a6a71f443c4535197ee0e1c5e7534f950a02344d0534d94ee0e1c532460387d619ec307401d8c06007411b437f87820dfa5d5c66f00d617cc14088c51077218c41d4b2997560d441a38b2897572cf41a58baa868b2964519834514ed4d2e08184ee85230bdc012829102d60e029a4c6490c8a1ee29a3c28506f90b8e0fc82e2a68b0b2c5be44ed87da040c27653438eae0dfa9a0cbe715ea0e1c5e443fd8fa20ff23f6c8ad0fd94cfe0fd864104650e061e08380a67b0f043ab8380a67707ac04f80e6857b0f1415e5339877e07b41eb533785721aa635486a50c1d4cd60fb806b05054cce0a8814d1e653efe7df93331ef611947ce53339f7e4ccc2318f7ea66711a47dfcf8f1f1611ec7bb4f5390661fc2067cfbf1d42033c7a94fbf81a203547174e919f8605347504c299d2205347df4c1d983a30a42d08c20a6631efc3bc528587c619c4942932aa65f11ac2339210a65b00d4994532b83ee01cc14153298c3a0fd243cc8ad10f14c9e07a80370a0e4a7c992d2970231200e4568802a6470d5c383480590c62012990c5f70bf21d8a93ac64b24e94c7e3e9878ca63b0eac98dc7d307b54c663e183cea62f175c3e584c90bc94c560f783da8f23027c04c879100a60092989c61b005a4ac2988c06b25754c3e30d87710d154c3630f866f03ee01ac95a8281261720cc40f53098db2144c079811905c603ac3ff530782a205347ef5305829a144c08c484580e60a02075c8f11089039607581bf01c94c0e0a68fc4a6030b1416789caa1134224311861f24314226843861b211140d6129824720694bfe8268241215d491e97f92030c42491a97fc61b0c3a4812192c3bb06494b4e1db92d2a5fb0cac93a42f3804a49dc179833ca5f701f422b52f982ca058422b52f78bc249e4012815f03a520f647f883c9f6f3ea41208fb6a5eb175c2f2818325e722c4405c8f910154bc63a987510c1d4bbe0f780b501d14bb682990b104823aaa11ac1fb04694b8e03e8458a4eb07ec93a4f97a28211948984f899f12480c97191f29f133e2423384651f2d3e26917847f1f114bae7788f1d08ca3c2a1eec3bf07b94ba63138660a5cf06cc06c45c98eaa17243c652e582b21602971c46d08ca3de2970c695058a1afa24dc5e30182126a96fc07d08b54b762e483b30f1d4b6e7788f1d08fe38e296cd2d9240611f47cb52d988f612047bc4f939f26490423f91fea5af175c0f492d30bca4b5643688b7917222da969c1e907a54b4601e928d00494b3e3a7815b06d94b361e0875f07fb1a6c3dc41ad80820ff20d5c1ab037606b2103c619040d4b2e41087eb91e61faa964c6a10d994b1e0b985d2a58b15d43b285d2a58707cc40f8206a5831f443c352bf8bd24af64658822a57700a423c80cf01214ae612a82048bf717ec2fa8412a56f1dbc28c8708a56b07cc0198208a56719b434352b183e60822957c66f0d0d4ab641588c8a55721d4465c8e911954aa63b887088fbf1f7c471870891071cd409f833c90e7220c4788872a54f1ab426852a5910623c440f52a38c4200e428d83f4a543141c07a811aa53f188c104529d8e6a04fc2a6529b87ca1b5c07a84dea533046c94bc825100323444005295807e0ff2948c69f0d991b3e35082bc8d1b0fac94846898c8209ac1988057046d17a634685e90d111b2e36587a30d9d4a4e33684690d154a4633d808708b14a3e0a8873f13414a3607f80fd03a54a2e42288f111bd126e355849aa5130f9c24483fd0bee1162943c3c50575497e2f186ab093d1e460c581930132074c07e925e8f1f1e3c3cf8790a4bf07ec05180250316064c92f52818bc6126a43fc8ad10fd234e3ce86bf11fa23fc469487d91e2220a3edc7db10f9410e1f39280918f19bc3369042906723c4419489588d2447a423c7df11291f763ee88c6905b20b44798846a50b112c3f18838a50723cc41652818c5614bc1ff527f87ce18a41fe42b7878a0ada93ec02f005a00a4013927d1e8a221e1f383fc8fc71f8c443527d9e8a18a47a6482b91e220aa93dc849106f23a441b47f991ae1fe293cc139027a009293bc13b026e00921edc3bf07b549d602d8236a4e7215c47f88f487a30edc1e8527188f63c6260cca851846156460c526f82c2059422d526da4da46bc23f919ea4db11b423391a4a4d706fc0e381a8840b07cc10252698f4e1e7c1458380a4cf0b2416989c88d63499c35a86b12221499e88986b723c5499693284ad8972130c2568c0aa4cb498c61084c513e9498e25b84bb094627da930c05324bf015c0e9525d85920b4c4e9525b807e0ffa80ec4f70a12407292cd25924b600a40168f30a4b7496472180331c4d49660158031006e38a292bc1e9079d) (ReplayFast.packedGroup 6 0x4fa6407886c81b302a406c53e78fa24b229ddd3bf050a0f6c0dd81bf27754f963d5939491ab1d3c46a53e38faa4c5299ec28526794ede0ab93b682c3057c0b08024a76f0e2c9db53e183de4c6a445c89d11154f7e32a80630ff904860af8121034d4ef63d087a90f1923e60b188f9277a069c080935ea7bb119c89153db8e5a1ee234cc4430d3212129ecc75b06fe1bc637887b8a7af07b49eac7d507b54ef60b193bca7a719e414953d18ebe0e029e7c4e30b2e1ea42a653cd8fb24f2e40f92b0a793055c1c38186a78f0e343e183d0a78b07649e193a387164e8a9e1c5b727831f042f253bf850a1e7c3d18381038e4e529dec28527774e543d58380a773055c9dbc74b06dd4ed63e183d10ef64ece4628866a76300fc1fd539b83664e6a9c5c5e127154ebe414887aa75b1d3c2218580a757027407253a9815e121a9d3c09d012e00929d2c59b0b32138c2ea53a38e96055c1dc85b70f8207742eb88af1162215c40588c506de0db40c281870ef61de4942806b0cde1b64079808d0d0e232441980eb10320a0417187290d2e2072348c0eb10320b8c394869110394e86054848708561afa9cfc2c7014e4e6a9cec03d01454e6e1e8937f01b14e6605980e8a72f02d49cac285250d4e4e4058814a7231dec9c7c81111f54bfe0c392ff01b14e360ad8580a5eb4bd42f252e7a5ce061a9c5c7350f714e263208234a70f192c20a40e3838e038a9c2c7490b011e4e95e868a8227044c0c246c18f62153a35dc6c10f261aea9c1c1db27031f341e8537f8ff621b29bec0b5250d4dee3e783d0a6f302d499753778f9e0f4496ad2d50bc94dd646886bea6e711c47aa5371830e4bcc2f248db90de236a9b3c5e5268f22dc46c5337816a0a14997c6a1250d4cb63559286a6531a6415853278c7e199298cc2792613022414d53059d4a143c75a53018c520fe23fec0db0ffa1afa97fc7f9101915fe3a4857ea5eb1dec46288b0a5cb093c82c52d98fc2204a96bc1b9117d1ff63fe88daa5731a7c24e52b78e92235294fc6a10571217e42f88baa50b1de430d877a852307fc1484791807a1e425d5c1f717550bce1e182f2857707ec15d5257878a4cda81ac1f926113e4e0ee92f496534d745944907a06a4bfa482c02b2609240e30d92b69203188c95448ff876e4b5a47ed2d91f2523e61e0936691ef11b4997475388fe4cb21fec75307f923ce039928491e30f149a34345944e0d12476c2d1260123a61db931891c707cc99348dd87be4ca2422c6711089235e3ea86cc91ab176497248b9806e4a7a456c6232561081e0f982069143186495c42e183f20b82100c1f304010f4e1db83d284ff07dc13f428383ee0a0a140c1f70501113e1f1844e8bcb175c2f2432787760c9a110c1f5044108760fa821c843f07d410f421b83ea086a158c3bd0561112e1f1844a86530eec194432387760c8a190c3bb06410abe1de82ae840707cc101427d83ee09f2172c1f905c921c61db9256879f0edc1e743cd876e0f321fac3df07e913761f284dc88130f8420444d987ca1362270c3e509c1136e1f284da8b0317642c044858bba12123f7c8710fdd21be438886e90bf21c442f47fd90e21ff20dcc8b90371203e45c880e911f22e44474863917222823fdc8b90ff50036431800c9053218c41447f790c61fda426c86310991f8645687e08feb22b43fa4897915a225a03ac8d700e91f9646b87e491a3235c46a488d91ae2232372c8ed0dc9231647c88f6913b23e444e485991f2216240ec8ff10391f9e47f87e6913723fc44d485791fe215a427c8ff109d0576468815c9187234447148a991a222a2430c8d110c121564688854914f23a4453484191d221023f9c8e90fe5214e4798852907f23cc41f481991e220623ecc8f10fb1224647888908f3b24143ce48c192021e7245fc9070f3922f6481879c903b23f43ce46e591ba1b922f9c8c10be5206e45f85f2903322f42f94817918a17ca409c8c30be506e640d81b8900f20640dc47ef903a06e23f4c81703711f9e40981b882bb201c0ae40758fde01d2028c7e700a11f963f48050801b1f9400647e18fc200323ecc7d9001908260f9861b04114dbe020852b07fd0db61dc836c86df0ee41b7457f8bb215fa243c5dd090d11261f18448889b0f8c226444787c6111a26fc3e509bd4076288901ca4b70f9c92d460383fa180a9a1c3c126854d2e1f6934aa5fb192c97e531783ce4c5a969c7cf25a54cae338932aa5f30fac97c52fb87d64bea96fc3eb25bd4a8e1ef92a2a56b187c95a52cf87724b3a971c3eb25c506b61f381aca52b0f9c94a46cf878a1b3a15cc3c505710afe1e282be893f178c24f536187d6496a2c9c5df0b250fee1f383fa87ff0f9c1ff43f987ce0fe222bc3eb08ad11561f584548933178c24c44978bc6125a24ec5e309390cee1e1833a867f0f0c19f434187860d021c1c3c107050df61e0837c86f70f041bd423783f608da119c1fb046508e60fd823889e30fb4278423183f608c220ac3e9082915462f085508a9f17842a7454d8bc2153219cc3c306710cf61e1833c85ef07fc17b429383fa0a4a20bc3e9082d104e1f48412881f0fa4207441187d2104222cc3eb08b1116e1f5845a89df0fb427745498bc215222a5c5e10a950f661df83d887af0efc1eb459b8bbe166a2cbc5df0b2d16562ef85948b33)) (q (ReplayFast.packedGroup 6 0x14a492d4d358db2519c69a4d3b81ea03cc69d946d1a6951ce08c814d18f151c6383946f8abe1372a36c3c1078651ae08686f705ed51a6314925aa8cf0f041e186d10dae0bdc0868d3a831320240c454658e7e1c1aa31c8cb0d094c8e3f98090869b132c074434b8db203cc1a582e3109603ac40188df264604621a5c34b069a04649b18706a8c3184c3598686a8bf01ac049545d8cde4cd23f9c7f3104517b641087dd1046232c30c86b30d0e17b432c545b806e046494b8204a8b318fc20a54538dc603ec26e5451a562512e383944791862092699c2551a65504e1298d32a81b1bac9a552b989964ae29fec3b90e962072427c84f10c94ee69d782048deb07f40fd82b88de31bd437853918e961dea977c02526be4ff2965c037040149ce04681d9030d1c4e31592948e1b1c3438986a897a74a1c15e8289044e183a5e7c695098e0b2c35f4bb7978a15cc52e4bad838a166a5a2c7a10f621b22530c14d1ff5216e9658204816302c4059802482ab022c0aa81868f77055c3a5836c8eef1ccc1a04669874e0f6a06cc1e70966036200ec1ef016a0074a289286864716dc0c3401d83de48d4a1380b503fa09e403d944928a6082ca2b83230cd2027c04e8295072a0f6c1eb87a106ba007493a877718aa315c5858bd3154e1eec5db47778eee31643408c228eef216c555877724f2512a42dc68115e62f1c5d68a810f770e2c9dc944510a2216a3bbd2ef155519a6334832328ae48d4a13808903de027c14a839507b62c2c62b8bd3154e30843dd8b448cd3509c91a808928920c8c04f8395052a07bc1ed87bb07ae19a405a945306ba49d400e87a50f4209e40fe83bf179e298493980570d124e9c9688c4d020a194c18986fb0eed49ce939838b15563164977c54f289529865308bd4a4e72874586855f0a9e2bfa5e7d07b1dd2094c889466996b219a45174b4583ae2cc62df93908cd32aec59881d7272216fc5a24327a88e3162191c1ef28ae02d491a9453056a51240449427064e2f3c0ee8323146a28c43e085b70cd24e449ca8a288cd31a045164323a4e64bbc3e58bcf03ba05cc5e4835d068607bc19380b5246a514c10582790112509c14a8395286619a45588a5b14ce2a1c329872302ae12f42f28f931166044442888eb06461d0c16e86fb062519a6340866914bd4bbe5e781dd064e515c13c92350112509c55785b7072a19a45315273979e07740f7832728ae02d491a9453056a0224a139273155a2abc3e385b727224e545315273979e07740b981ef016a48d4a29944917920d7419394570112509c1df87cb07420f6c3d28395286649cc3298c4d26aa1a2432092e90bf2074c11b815300324bbc17b84a1062604447c9527395624e445324bcf864e515c91a9449284e2f3c939809f144549ce04f8a1f24e628843298667189949ce3408a16989b453c7958253214d2f3e19392352892027c5064bc983de49ca580c25720b10c9ea2d8571189a1f040f181ef016a48d403d94530416512413c81fd0112515c04f809d052a0e54a0683db07ae1e841ae801d24ea2f245888af515aa12f409885e511662144193872b289e2c025e4d40d03c651645e78681179219a60ab838b0cd12f3e3e081e327222f245d09413026222cc42883270e56513c5e7539187164e42a2ccbd907165162334c6692771516e0f7834324e551665888bd90b6e4ee40ab8668a0df5164a2d906f04a6440aa2dc26104b64122a2ccea11daa0954734545787424f8a626d23528ae027c626545783de1eeca154c4d83de02d4a29820b189a0d749395455a4ee0094174833ca8a70af4a28c7a3285531369779449016a07bc1d083db0f460af493a801d07ae0d0c3d081e3246a01ec0fe9427094202742b88b15177630ac09885b50bca22cc42883270e563134a27d2790a9d2036468880ca5a301ec0fe92d0a89b17dc32f544b8abe3122a24c1ef06c249caa23c573155529862b98a6086530b741945445869e04c4a21c723064d49ce1d083d6a37f46fc8de873f24a946fe39d8741237d1dde5ea8c59161a1d2c1c5815706de49cc3bb4c47988e2aa42ad8a98988f15742b98c46a88315b42b08a94a87f15bc2b68a20a87b19445af54398ade50e2a1dc5a1144550e62b68555153948d61d0829ea3eb3efc47b91f508fe48d2a1bc5711831041e085810703a52c262d985b50b3e2c22a1ac4e30a9150cea1985b30b6e285aa19ca870b6a288aa18c4e30a6d50be24f84cca85b16cc2da85ad15f950ae1d083daa8530d843d183dca84f0e949f0542584d61992a11c79f0d99508635580c10939507e1b7941d90b2219a9bdc1e926f5506e42b836ea71b1d3c9c64669a7fe061a333c6670bea19a2973c1d90ff6203c973533d82c64cf2a0cc0bd045a0af2a0bc4e30a9950163559404a82b0adc0e68340a827077425e93c2a8234ffc0c2540fa81a2c342df8c22a81b16dc2d98af4a817223445a5409827e153a97ac7c125e9501e9af82bca80b030415e540382d2074aa00d38f030d4ffe407885ca723055c3a59391030d4ff61439286825f0ee442b87e706da04bc16e833ca7f7218c42e53bb89c64a721cac39527754cb6060932ca7f31ebc3c653d987824f629fbc1c701d14fd63238414a7e7202c0c3537783d24dda7cbcf9722354fc678d8e7304863a129f7c89d11614fb61e893eb830e) (ReplayFast.packedGroup 6 0x31e410583c1078632526d0c7e9007631e410583c10786531c10288271006046c0b98c9598ca0bdc30085f929993196009801f01451fa6a328c78864b0fd49558686828f0f0c1df814706c6531c17e803b04764a9c6554147868600eca3682dd18f20f041da83c329ba17bc36886d70da60bdc63280ed05f23684a42823b040a359464a881f104e012441588030442087c08c811b02620c94153814702ee1fa2a6ec3c3077e0d8c01d946d04760814a7288251186380448082f91b4133fe01d946d19fe536c67682fd1a16140c36b82f919de521411d8205104a230c4808d06a9b70d0c63c820b07860efc136834485ab001410d4149a9ae00ec27e946d18f20314a6e823f029233fc65782d51a16140c36b8205104e20944118ce910f2230c42083f50e12536c14a8ce71a0e0a8c34082d8a9b70d0c18a42d5a8da33fc63c823f018a00ec180820519de209c4118879108213dc1fa8ce905aa339ca508cf708ca341a0a4cc7929ba08fc06294d7007613f41028827104a200c3f688c329b6052428894c718f200eca09c23f28260812a63c0ed298d0526a3683c107860efc28d8c9501ea1b5c95081190e0e1c240a4834f06aa14e41c58b9c8a731beca3682dd07820f0c1df834f06aa2e745d281570a7216740c3880910ae0db43dd86d50e115376a6b84fd29ba00eca368c7129ce53a4a728435192953a617e84351955539e21a8c80a9cb53841024c71886a31c2a6ecc79047a33a463c823d29ba35b417e8d5aa9bb31e411e803b28da4ac4a708d64a9af13f4a368c79198236c4678803729ae5374a70820529c708f46af54e18dae141c07a94df903e209c41288911006230c26e81190abe1c1aa6ec0c5006e31e46e282fd1b1e08fc10288270fda3214a6dc0490296019aa6bc03728da36c407a8c7907820f0c6af823d040a209c40194d71a9601eca6a860705ee004c051817309f6046a954c5070dae4aa2a6bcc791abe08f401b946d1b62081441288c3103e224407a827929ae141c36b94d9a8e2238aa6bcdc506020a6227ed4b9297a181c17f84fd29ae330216ac2a307920b52a6bd4d5053113f617d8c79007613f44738829040a519611e823f1ab513f617d94bd0da20c0ca3684fd199e337c65f850328c953561e083c5296513f601e82fb297a17e4368860102020c0ca3694d729aa13cc27e85030a2a522c6fc44fda9aa13cc01e8e0509fa522c70a54d58e0e535470f54d785f652f42fc860129aa31e410583c3077e365c1398a26a9ab31e410594cca9a731e4105826ca99b09b433254b9886631e41218203104a208446187dd1b8252e46e08c790c66090c327820b0f6e1e9c1df8659299a371418082fd1b3a363c3648d5f04de0f2459d54d19a96533e1518d5ea99b51b46d8873d0dae363c17c82fb1b3a33c42838900a99715dc2264da7840634ce95e8686997332e4a508cc8998b0b2c3434c8985960b4c51d4c7998f233146448d331b4d532630382929b4f369c2148c848fd71fac4108200a98f03d41e083c328da0bdc3768e04a98b03cc07a8d1328da3492a61c15100cd3226699843508363222045c08b0fb1530671185151c211fa642887e8a97f1f7432c54bd87820f0ca5dc10105ed52e63598d5ea96f0a4c14c54b5a9420a62a59c07b052552c60d08298a95f01ac04854ad88ca4acaa55c5ff047152861e083c51b9b19ec0438292998b31e466286291b9950de40f82029b9b34cca1b8429087e3732a1bcc89084e327a53fd4a1182e50dc53f54a98ae2305a338c6710895529e16982cb16e95296542949da93a2ebaa51c9e5139a0b244fa54a18a7a30642ab855f1501527e2ff8458a93b0d1c1a78be6998b31e41fc8cc5110d34f630a8d3ca9372a8c2cf8aa8840f00b410354998c460812a4bc55f0ae227ea4fec9fd13421564501548d819a4a3aa42c3c3077e0d8a69fc5dd015e06e24c6c98d06922642662c4f31a660f041e183c5001e004c0138041007e08c411c823b0c02190417b8cc51a7e37346448cf51a3a35eca3bc61901e64a9e10288271006350e0a681189a7f34fc680842b18e1350624180c5254d34fe1e083c305ee13cc2148c75193e31fc30c80f30402209c41288031186046c0bf8c990a5232ac69ec6d928f134ee40f88270fb2200c045811a998b3354662842b18d534de44b88269a6b0bdc1884d3387860f14686c64b00b608e2672c61f25624af49494c79a91a34dc69d8ce518f234fc65bc629035931e6686861918f22094461948d1a6e521469e8d3b19ca410c6a18d350a1651da63ccd0d18f232dc95a8d4098f334ec672948d1a6e410c6a18d351a1a4db469f8619290a34f4285873b0e0e239c4148d33005a31e2a4ac017014534ce68686191a660812a49c03b0c4a0fd443d949190524ac2a47c81f104e208c43e87f51196112c04884b50d0d522e0ce812ca90b521469f8d3b19ca522c69b948d886a31e2a45c62926dd522603688270fea024aa43c4890d19521669d8ce5086634dca3fc0410a560feaa3dc04107f534ee69d947f28f5520e2c192dea90301cc338844ca8ff34ec27985111a6e51ce31583f8a827209c401947c9a77343401b8d3b2826209c4019472a82731e46869413259551f60a78118a8f7144c6a154798e76144c38354778e761c1aa33c62b28cd1c0e41288c30e0551d6375871aa8cf))) (q (q (ReplayFast.packedGroup 6 0x812107c1f5041e084496c42df904e21e41fa827b88ca336a026c0f318ba189401d83df0a22013465f8215860e111466f404d98f207d41e083b507860f141df8319047e2e7c5b18ba5040a0da415182ab04f60eb41d788270fc22b445da804d03b64f1c3f38864831306244778189042a144416a850f1a150b56312803b18f20c1c9588ced1a0e33a440f8319047e19bc151883310560b541404215852a14446734189852a062467382951a8e03cc312803b2562209c41288031186046410a8d57029e0c1c6a442158db20b7a0c4c189086a31fa0c4c2150312111407982150c4a00ec63c83c52562209c411880310f221047118d6d075e04641fa823d05462e2c34082d900c232aa31ac2e305ca0c641b4818727d223a2222c625007631e40fa88b9071f1b640798827104a200c461811905bf15cc38341898c4a00ec1ef838518f207d41e083b5078a317c68586d92562341c6748827104a20a433782a310f2230c40b8b6d075a0fd438486370c6a0da41b58ac708f61dac40e8188842b08546c38c7907860f146b582a316c60c1c156c3191b3102ae07d80aa84fb189401d92b0842b189401d83072562209c43c83f508f608540d087850ba9085663c83c3078a360c6ca831916c60a8c6b340ab8dc6137a03ac87b028e01d46ce8cef007618946b980f3042a02ac413421598f2081411e8d5c815714444018119029a320a03ac87b028e01d46608cbd195e00ec31292b1103e209c4128823100621e4465830d19b603ac4198c5d015632e4232851107e9084e232866d0d1503de63c81f507820f1410a8213102e1f643358069052501d643d814700ea03da0aec31906b103de67880371aea318c186831304fa370430f92b1103e209c4128823106603ac40188cb0156352c29c94d4815721841a180f318f20ed41b3866f02ba0b94170827f05061db43b486dd063a0a8c15682ab00e222fc05581b903ae03da13eccf10eca1c546e0803718c6187c958881f104a208c41980eb10c2232c0ae8d4b29aa19ac2ff8d5f0d0a1acc356865f1b7505760798c79076a0d9c337827f05060b941c8839305c21a1415682ab00e21b7437087cd02f60c7496b4075862601d4675815d04f20a620aec03b0c4a4ac441388791a8e1444a5083f51afa11946c340758076189495888231196207c075883300ea14440ae8ce72942535467b8d070cd617dc30384650d161d9438d415d86ce057413f827d0be20024172415d996631e207bc36710c20e3c0f087c307a621b443281b9103a03dc038874902b902ae1e083bf022a0e3452e40758c4a00ec5b58d0f256203cc1ef8c7903ea0ed41e183c5077e207c413880310f2046c08c83f502f605dc5e58387174a2ddc18e82df042a084c40c87d90cd6111405594d500ea31844034bcb87822f2a687c0f30c4a00ec1e083672562209c4018119179715cc5e54b6b98f20f041e28b6b19ce0d9c5b68cb3854633a25b5c6250076528467b8d0725621194413887907e923be2888cea919b21bc477487b9a3210d463a42a798f20ed415382a925ad21d623d88dc9087338c28d8d2e8a7317dc303871a89fb08742f782e2828f51b40a384fd1a3232cc69285391a5e0c0c17e830119c6531c2828ce31a2a345c4218d0f1a2a338c63c83c5077e21d468882a3079228ea43ac14b18e9210e01c83c1077e5284a6a8d1f1a5a3444335846507920fd443d8875100a232c08d868b07162eda29cc14709fa32cca368d251a322334a5e8ce30a72343ca5082951a3e345c69692a908ca239443c92a28a73051c696814728da349436b84fd1966346428188cd297a338c1e083c305ee004c076801f00322dac3848707007231e495489031a2e349c17c81a11a2a028c6888245018a0a8c4218801023604640eb85389087210c43b82d90d024a8a67fd46f02312dae28186d707be31e40fa88df118620cc44884dd09be14f42ba8b6b25be347c67f884496d731e40fa866b0bfe17cc20a86391a3923364668d2c91c30f041e283bf16ea0e245b548cd8c0e5354687946d1a4a140c36b8c790cde233400494c519c60bfc68b87710e12237c4198cff0501233630394d51a1e19bc2fc860128da349428186d71b26338c17f8d170ee21c2446688e1112e232c26f8d51261d364e303946d1a4a140c36b8d9311ca36843844d938dae364a6d0c60729aa343c63c820b078a1dc468b82f91a2a344412282a318ea09b40a58a24919b0f7c63c81f5119a204c34286330d5a197c6944d938a0a225c43c84df254635462ba846525be347a67fc2a31a21333e415821e89fb051c68c861d1a59051ea368c79028e18943118db11b8a0bf41818d8f19e208fc01b94c72596209c401814989f651f20a3d46d18f252e427e94d7007605240a38ccf195e03d42828cff19be0bf465f823f040a209c4018119029631aa67fd4d709fa52e40a48147195e51b4667803b29ca31e464fc23d1975051ea368c7919fe051c6fe8c9f1aa208f46b44d518076539264fd46d1bfa141407a803b18f2387c17e8d97047e081441388030232052c64f4c958aba13723f4c03b0fd208120a3c03b28da31e40a384f30a0a145c28d8e051bf2189c37682fd0e36364c3b28785047e0814700882311963254345866b0cde53546a84c959c021194a5a8dd6828f051c6d086fb192a4aae1d68314992b) (ReplayFast.packedGroup 6 0x19ec22d476d90524ad2049c03f0082009c008862b07ee18a402f84fb01251da61d9829e8e7b098482e46318cda11b4225838f1a821a1a2d2c29b053e0e5c149438f80da11b4048409381260e3a1dac2531f99024e04984f91cbd024e2fb8611076a024c27c901308b210ac8058489087a406a202c5cd0baa05942cd4093812613e4817420784b6081a049c09309f23ed2049c46d0cda01b412d8205103e209c411887d0fea232c225844d2576024404986870d16120c2ba85a5018a05cc356876509a2174c80a43b589f23cfa02fc02700220ed402f843f0809112e036866d089510162fb86111cba390c72f8e270dae4ad440f8827104a22443fa88c30e121c1c48087650ede1cf47278e591c9a0be472580ab0aea116c2e98e5502e601b4236809280bf17dc30885f5004e004400780f500be1b5c3b488071cf238a4202889111be1db2202c3e509ba137c29e8575082a116c7378e710c6201b4336846d12d6101496c48078dae03d41f281f3100e38fc1c984dd09be14f42ba841508b638d471b86310cda15dc2f98e3b1186200438492a10eca4b1a1c9c1f30725201e0f98393100d205e41488b8900f201c36b80f509ba14f420a853f1e0d201e36b92b5104a230ca3c47698c221b5c3b488e528f11da607a87688fd34aa40be88e510064a823b6c6d728f11da640189048d230cac11b4635900a241202fc611004e017c72080f51ea2096c953405f81ea184401383e50c6a42ac797825b0d22465c85581f31e5e017c102469184b6009ca3b463581ea17dc30885f5004e0044007843f1cf64ad440f88271046224440188cb023605cc0bf8f290c6a3b1c055857508b6174c78a87650cda11b4345463581ea39ec95a88271006046c0bf8f2902fa3bac0b9881f112207cc1f282f91db2096431a83af0ba615d426d853d080a1054784444b88da112a02fc8271006046402f86359a762d0414f844585f209da1dac6110bea009c00783b5205640b47d88f3b088a14f420a853f200d111636b92b5103e209444888c309ba1c1c48080fb0e7e3fd47ed82f91fd50ed622284150a7a1a441da8f2b0c6a4952348cfa31c7a18d60a68634876b03d4348814d07691a4607a8635215218de99292b48c6b03d436b84dd0bcf22644028118888b111484792291e0a13f60a688e2888b03d429f8429076b3cb473b86d703e613741c9cd3711710e3e27d84f920590b563d487a1054f1c543c442158bee17d424484130423005c22c4189851605ac1bd4155847a081203ad283104101c62c1934a80df0c6465f404d90f6051c026807500de0c4c0388435190501c601d86252562209c401807118e213cc079811b023206040aa8435193105560e787b30a3e15341e083bf0ae615749a840718c4a00ec27981cf0f660efc6758d732562209c412880310f221841fa871700e205540c0838b070e360c604851f0a9a156c5fc415599d613cc0e081c90236047407a8d810a3e069ca1f81438ae62c32038cd7319d613cc1e081c1039201c408d839301ea360428f81a71b0616cc56d407189e6073c1e087b3077e06046c1851f176e36042a6838d01ea2f442ae811880df01d4026887b028e01bc1888625007601c414a814319d60b546734143807605544138803103e20cc0a18d71052a351c2798c791b0e356433782a305020024a3e41558c4a1fa20a1c0f3007613cc63c882710060464a738319078615cc2b78bb880e313cc63c8cbd195e32fc079941280df21ec03a804d09e6051c0378cbd042a32ba037c87b00ea01340a382950c4a00ec1ef84f318f207d40e787b3060e01bc6758ce71a0e342c33786d92562207c413881910f218bc31c83f519ea11c42328cfb19ee01f42448457282e103a037c307052a0e14312803b07be13cc63c81f5076a062407982111aae31a471192b1103e209c4018879023604641fa81d708f632ac02481430fb201bc038939302a90846312803b071e4ac20c4c625007613cc63c81f51b0e362c45c94e1104e360443c83f508f611c42328d831afe35f42c192fb0912106c6bd4075809a13cc43d814718f235d46608cf100ea0c6418e831f1b1e06242228dc1042200dc0a38d7501e6330414a8d4b2562209c401811b0232075c4118841104a230c40f80eb0cde0e146318c7903ea0ed41e283bf0db20b94384890306d20dac3b58635030e357c1538947101208f434882d6888b188c108c3071b890626678803703124ac430f8dc0831336746ba8cf101e600dc279881f104e2244401811b023206046da831301e613cc28f8db10dc6325203acc7929c603cc01b82df1b8a01d46ce820101e613cc40f882701d6200c171811b0dc606046d8851f1b6901d601b80f318f2084410e404d90f601d4026818885bf188c36c820505c603ac40f421d85be207c10285eb0bce0b8c416821c85bf20ac07584fc84230a54a68418999820a546a581471aea33c4079838518f207d41e283bf05be08440c4844516ee0c1c6e283ad075e22e46e08ac71716207c0ed876f01d618d2222c2951a96533c63c4211852a352c6788c7907860f14289821085bf0a546a58cf118f20f0c1e286d9042337141838d8f1abe0c640a782a3146d06266788c790786363c18c8210809b01d443d8147031201346574211829e2952026c511028e32f40268cb90c4a00ec63c82df193e)) (q (ReplayFast.packedGroup 6 0xbaa42cc6d905c5207637584f08c1b109c3064687806e4a6410241798aee1a1c0bc481b8c5614a41ff481781e61b649b58d3c8fff07cc45c930b1089183621f860c8fe318ac92d47efa52e1f920a4c0f502911c1e28387068fd3511c10247e5806e0462306c5e10bc632343068c7a8fbf07dc15188448e031cec38047ad8b3e314a3d2c76f0e01140e36b85030e111c8601988a08af718cc024824f043d15e62bd857925ad1b1e3ff811a8d2f1c843638dbf0d2e410c68246978d2e053465142eb8dae0bac95047218e421b1c6df47218f5a177c2f1872119b24bec6f18e1d08d2383c3ef87a48e431c846f1846d1c391c863908e1d0902383c3efcca30d2e14ac0a68d048f5b1f7c34b85e10f591f7e2f08c188f5b157ca5447a58f5a1e942ef85cd0b9e06843c4479d8fbe21da393cbf318860b245c546c7886a328a34bc5e30d8e37cc34b84cc8e43177c2f1845708aa00442fb83fe8d8f1ed43d284a10d8e1c843938a81094e2a9a393c4a509622a0a390c5e3151229ec25e8a8a8dc300ec9dc83f48dbf0464175d3630e1108ae19e833f05d608ac30740e381c61b7c55085b715491b7e2d185ab155518be31785e48db74a5407046978f6a1e9436445f38be60f4a317d3470d7d17ce9ba886a898316fc260808d03b21efc1c682d327364fb22bec76102de0e02203c38d07162972192c66d0c3a0c92201c6e10e960b920bac05b270d04ce1cd934281c7286ca1d8a1c80a306ec071400b80a205d451b800b0082390c07a86d709e600440078e790266225c3f184df09ba15d429e845b1ce2112c29f8483158d04ce73c861b0082390c07a86d709e6009c472870701f239dc20184dd026614fc31f8e6e88072264402857302310866a4b89fc81f31854a3c4051804e01440ba8623146e13cc07c81f30dae537c45c42179006225c67f41f9809e087a07cc05102ea188c36b8a3709e60104013800f2562207c412889111861374383853d0a7e1cec72994591cb502b6320869080a305d451b804101ea188c36b84f3004e4ac441288c30e1201443b88e5c80a313cc36b8623004e010407a92b1104a230c38380510e7e3932028c04101ea03ec72582f91c9d002e0ba86d7146e13cc0498041004e003c1f2866b0bfe03e4028800b01ea390c72a8623115a207c412887d1032230c383873b0e7e396c726866504d6391431c8e530826120c2258e5c80a328dc0ba80f90dae13cc0208027001e01447218e5503e6188c03693cb0bfe19ac1f2889110321f6426e853d080e2952028ca3702ea03e42ff86d709e6024c01383e500a207e40568e7100da04cc44c884711222014426800d11be0464171814f1a7a39a473b82170c3639e210bc5ff0cd617cc10c94251cc102b60ba8623146e01440fc86d709e622fa028c051015a085c40b82170c461b5c279889911ce536210bc5ff0dae13cc0138e6702662264402896b042d05e6036846b299504ce279800f02f21372056c1f31cf1014607c86070bfe009c009800f09ae186c3f48051015a07cc7388e631cce39ac236837105ee4a740bc896c815b186c33586d707ca02b40998818842f39ac17c8119029e39a2099c02701f217fc36b84f3001e0f9444884dd0a7a105409987d9080e39bc2ae8636826701b42018efc80a3009c30d87e90cd61b5c27983e503ee04cc0288818826707dc056c0270c361fa440f88b91cce39ac17c80ad1cd1014603581f710664cd4028828081f319ac36b84f30082009c00783e50cf618bc16e80f91c8639e473180f50c3607dc03587e90afa39ac99a828105f239a40568051103102b60208e4309e6009c3ff947c80a30f9444887d909be137409980ad042e101c967885900a103e631782dd004e0104279867b0cd61b5c1f281f30c461b6c95880f501f2207c4128c7318de397472388331032230c480930d266a1c2438386970e961ef439088c110b20db2317c0410c5e1b6c07d80f51c951b6e2798623001e009c36b867b2562209446187070e121ef40f9866b07ca207c40c88910bfe137c26e85d90a7a1d2420a86db0dbe14fc74a46df8e4e07cc035930d0fb20ef434b8133015a085c20387e50f391b6e74d8f0700d6101c3ec462f801e009c02084f30cf617fc33586d707ca390c73c8e631cce03d430d81f700d615f414082a102f2137444c8847109a00342f982e3042e0c5c11c8e6082f314f429f81788afb17fc33583e5107220dc44b87e11036137429e840702f3105473741759cf63cbc0ba881f256905d64488833004e010472f80f51cf628dc2798f2f0c3e23bc775857d1e2a07cc6548cad00220f94568863702f205d40bf8145029e3b6436d845b0cf63a74035945d261a1f6405681b90fde2174451862f11aa137a36dc4f30aea02ac17c8ec68afb15f479746878be2137a317c6df0dc60db22bec0411cbe03d473d8a3709e6024c013861f11de15f495a846d103e208c5b1887d119618c478f457d88da19b430f806d03e632a465683e50fe21fdc3fa887d119e209c225844d0d0e1a2c4a382050aee15f435687bf0d264cc4796823b0cc623d4317881d0db6204a5b1c06d0cda523a5a0c63f08252b4694c92b4958f10447374a55882a394a51bc09307f125ae0be92a0917f238c45f88b8928f186495848ef82fa4a6495848bf903e209444888c328e120b62ff8234900f) (ReplayFast.packedGroup 6 0x4d4a179c43d05e5508e1f6944ea68f06f49a3541594e6075c573541381ca1b0c34d829b053e09c413b835f072e1ed400b8292a7731bb49dc540d83fa0a6aa01cb8f05922fda5c6d40317192c2e58582c915914fa62df85ab18351ed63db87ab0f6a1e8c9f4540b8ce61162a04cc5518020b245c95403988a0b245fa53f780f201dc0e953ed80aa104a5a8cb570aaa2d429f4d34904714f2e0dd93f6a793071419e53c78ce64b8a9e1c56f18014ee69538536987b15bc2b48c3ca75b007c09653a1838e0e0a073c1bd01cd4e7e2728a50a7370d841ec538f8abe2e325f7cc010ad62fba9c3c5ab17c133ee3508cfaa6eb1bac0818312992b007453b439987320bbc64a536b83fa07ec0ff9414a6c707fc1a053519d0a094c81b4cdf8c86337a9a5c1fb04d94d1e0e680e881cf0734073533d89ca153299ac16307320b9c1bf530b83f607fc19d52efa7fa1d2c1c588f50ef14b663dd838b02ae504296ac63b0cbd4b3e177837ea043408427b9002a58f058c09952bb807a04b295cc4e5255315342a4813d08250fb61f683e90a914a9e0ff83ed0dee183a1eec36107b94a961b083a507b12e2e0fe81fb19192d7e5c5825d20dd030e06181d296b32d642b88b5ea54715cc611488b97a21a664458698a5431d240ac8779030b4e3c0c24a7b896e12ac53d52998ae62e4a931c56d14953a2e12a823d1d15496e07a8686a477337c138521d907e208281dc261048e094c81d52198ae22df28f8c2e71105474609f8340a38f094c7d851c387464f5a84bc2e70625424e2b68aa6988315cc62050838ade387283eca730ae630027c3c35f04dd3d2684282531ded3d161738f4502653c1e783826104aa39ca7a2c1c506813c562b88a2a9e0f426c1298f1a9dfb1f3c96a88709d2b04f411c4e6386c232ca730caa70ada2ab2722c03b07e938762b98c549c1f1c643164e05a4da3dc47b484651ed538067958f1108da38f26fcc73f240937ce20d8efe9bc7119446e4dd782de059c2774dbf8852489a6ddc13f067d369e01d8204999f333c40f4da19f4238fc2158f869b330d8413b4d93a8c6208a65fccbf103d3606419943683f318e40fc4d7fa46e3e8423392149afb20fc41082049af7076c1c688e8913b227443347f3806652bc3f982049ae735cc783841b1df135ce21a842923e135c6952844c854f1eac3d182a69aa303cc4824d498a36524a6a3c413017a0ada6a0cd0f00b61aac52a4d3f98aa2ab469dc559189534de1b883109a4b0d5c53a4d1d80ae08da122c25d048a3982547c55b0ace2a3a68bd0871e9e119c84b4c99993210ec2168e6c993332648404c3b98762ab4620cc410aca315264fcc9f212e421c23190a29a1f016c11a4d0b9cc2092473b4ceb80ae33aa682c571133d213e3e481e1109d30ee61d8aa70ac62a4a61dc5710ad630ea67fc56f288133d6359920299e333d46784cfb8d56133267ac6b70d6a40aa678d0190d66405a677c72302624b5a676cf49019a39ca675c331046d336e67586b519b533ae85386b72139339e6738e6d083639ba673c429086a41f266fc48f00b6104a66dc6b32135213ea22884f079d33660158e6c997f20cc4224cb9839a0382659c1ef07b932a6245868c99471fd41c74c9f993e420c234907e993f119423d9092993310d47394c9582c60dfa646c0b5056d320e45a88d10d7131ee63d907f08da3d1263dc47f08ca3d1a638c1bb038e0382637d2192476119c7d24c6983d6068a631c6d901e60b92630c1eb01c1317e1928ede98bb03cc42c46918bf217d4195869100320bda3c8c1fb0f2127f601689fc81b7131c06d4c538c3e369a568c03315a118de019863698871bd49774bd38d522f4a304c7ab28450bce30482f28f4b186c3d2432588ca0c922f6c2550bd90c8e0ee8322983307949cf48cf8b46233a605c03304092fe601b82048427187410943bd877a34fa34cc0af0d312f460ad93ac887b04ec21e47bb87161eea5e5c39f26792ede0ed93c6976b07749e1475387be1d4a422c1f7108922e60f988b890e31f3c4384ba58a4e50325cfc0b7257112a625480a903ca23a49bf80d685d7141c1754b8ba0de094412f8e7696db01ac5b5c66f05012d8e2c1845a96031cd4a044ac78c7618f43dc415d847e0572334c1ed0cd12a96142857c952f01ec03b928695171794a0584869507007c00980df032e028a52ac643082527ce3db87b10bc204f42a789f180aa074a257d26313e227cc2578c0a93e3131425589f08987295426284c3096e27d252aca55140212e44f94a55898e12ec610443d84520cfa212c25d04c62c02211c423187e15a455544238ac215bc54b441d83d602cc0e94419887a1064212842b0839106621e84191de2108c77b443d94aa109421e841c94ab1064776443d884a10f48f4441d883a4802212c431084910be0798686843f18cc10f4425886e107c90e441d887a10948f7441988323c6c20e8efe883310bc20c8f0493fb090442dc85b00cd25b663c8241047a31f22f1c5e3016e074a4b5c1db03ca07844c3494783d2078455447fb8ff611ec23291d08ff7471c23491c281b71a4c054886d10d61fec44788d12742036a47fc7cf11fd23be376871a91cb02142c5845a91ab1e8c3d587868bbf177ca0148cf82b222fa460c1dd030922fe0ee81869147076c9e448a186920d1c55442eb806e)))) (q (q (q (ReplayFast.packedGroup 6 0x2eca47bcd3506291f1e1a38bba8f0f0ecc2e447238ce6122c22a456396ce0b4c4ed44a58b8a1e1a110c1e704410fb67df91f511ee120423e91f88037006c1f694b880370fb4a62801a844302342da937083bf3db40668ece80371e8c9cd801a825f013c110401b8036158ca72801b0ac61294536869f236a253c95183ed297a1a3c3d881df0e462f045738beb07720e2c0ab874b0bba33bc8d8835f025e20245cc927317c51c8e0ef91b5076e0d541638ac916de2e141c681570e961774474886d10ca06e40988b6506be04ba2b1c3ed14da253c00d94bd0d3e1ab43e381e30ac6263c39182c714d6285452e8929124a12cc9e24723941e247c4918a39147e16dc9d184b30bc9158e2b8894e894b300c1638b948037253c536869f00361a3c3d894d7094a27a44ce89cf140a26bc4f089f712d60d544d4872302ae1d2c2ee80af11d20d7c60e44a5a9ae253c536869f00361a3c3d881e30ae2261c4c589a3132a16dc05785570ac626644cb8993094a248454584012869254e6e6829a929f29b434f86ad00362f7c5b094f329de535c4a78c0f1769253e4b282c712a6253c9d18b7292cb25944b493a31789535e1f694bd872e0a7a5b0c01b17be15bc4d041138b7a044a4ecc6812721271e5b089c6931f29341638a789243268c4c589951326266c4c785a711150fb63d183ed0cd2248400d89d9270f29cca71899c93b3006c49087a307da19a42b98bde8e474a8c4f489f7140a27644f081e10bba1c8c1c493fd10ca34fa951c7c9297946d605480a7170946c65d382c716c92f7ea6f8a0297332f8c2df8c0297034e1c5f449a987120e344d44b6793b60b1c5cc4a6da9ae1e8c9cd4a43a3621cec8da4a3d872e0e02490c7a327362d9c34f94d9124212fc2598b81058e2f7a490d4d916ce1a7ca7887ab0f460fb405080990ae2155c2b1892107661e342e58a41058e29b2490c1e70d1e1ec449082c7014e249c53c8a6914d629bc2d992a29243079c34787b11242293451e8a3f148616cc05492a3a846100454543ed87da006ca4a92a2a9b353c400d94d8a9c353844f74b678f464e6ca7a4b6196c20b4c5b354f5803653c42b88c88981f12fc2598c0ea9e72bac1638acca9e3006c3d1939b0ade5342a77cb9b058e3022a76c7ab284a275c52854d98ae25362a74c2c9134d533608684ee96c32d845d443ed8f460fb49cdc3a127354f26a6682989a6b0e5c69a539f85962b0a4eec7ab0f620e5c17393c906fd276e60382cb16fd275e1d782a6938f275c4e389da87db006c9a294ef0d3e197431d87b129d230f4623857307da4aa4a76939e931b27744c68355069e275a4eec9ed13420d1c4ee54ef803653bc2b994e8a9df26842b78a0296c30b2c5b04a8b8f822a2a98fc3a9263d53b64b382c712a12d9e1638b66938f0b244e3440d881a0172a75cb83058e2f92a70c9d505922822a6ec2a30ffd535e00d93449403535c50054d9a9c22682a6bd4d905a65372500d4d7140153a600d94d129cf53842b694e594e6538e1638a46a9c315b44ce54d1a9a22682a6fcb93058e3002a68ca77058e292a9a2d25d268a53442b694d997fe0b1c5c854d185a60b2c2b68b78a68b4d14682cd0514014d162b694d6a4bb534492e8c05058e2e5a92ed25d26895346a688a069913536464489910592262aa6ec2cb16f1536653a899f058e2922a6bc9cf059227a2a68d25d13d930f62b98c3ca99f0a641ed807b0376398a5c7c559171d4e3e2b8938ea99b01ec0514021802a00840515495801e5252a65c09f29712a261d6811f034529ee53d8a8909462a02a63c65d0d95284650a83491421293e52e8349149d53161d7829ea97b1ef46014189872e0b9c0c454b9875a0a7a60ec12f10c91eb63d68c1ca81326042b78932a80715346234d3f8f920f3a69dcae717820e2c6014c1da81e31623d6d40f1856503c3d64b8d820604b2190c131064127ce69f89f31a762a9a4f9c5710abe3112211cc1d13e62e342118d3b8aae2a6a4f9cc1d281234ec4f94c1d983a2e34211855714de0b245214b8d8ae2157c5c64c1da81227cc2ac9402960b2c1460e54b5a3ba1acc8ed54af88ce400aa54c2c9172951c6a38859aa92f1a0497a548fa91e1adc3598f1ca91f3c6c35a8f2aa8fb02dc24c54798f8e1f245ff547795c21a0457654718b3213a42ea40b381660172a37c02d05bd398e3d5829506fe518a00dc7a30036398ca274b058b6a167c58241e383d207740f18a14887b10f4a2a54658a9e311a61cca8f086610fc76d4a8fa39210d477345538aa615742b985691871154e5478a950aa62a72a31c6750525513ea27856f0ada27caa27d4090ae6108a585cb0b15cd51165808c46a883189c96a543b83d6027c07054138c86103a65cc1bd19714ea6059813b00b927ce4f98aaca54709c413b835f0f6948ee6038ae907162f0a4f9ca770592292a34dc2c916e5108e5538a730592291a00dc7a31cc6504c04e809f24764d1c9e58c470d96197434f869b0d3a1eac3d883ed2552153c953840114aa016c00d801913e609b430781d50686509427286eb025a0c4c1c2842319fe50ec2518befa5462a02211c68f084633fc5f788e910da223ca1d93a925334a64523543b8d3e2a242b98c3497df2fbc539523b8d861a7491d87b12826027404b827103f650dea118c47a872311aa12c3af0e1e) (ReplayFast.packedGroup 6 0x547e00a802302594eb600893acaa3b18f4396860eaa3700fc03e80a2aa3314741fc55178a1636daa8ac1ad0a69544e0e2854caa2335dc17d8d90aa1f540c31484392a1b10ec65048a5888e22942e0550b803204b2a84c52b2761541e28d80028b8317642eb85c0aa0b17642ed86d709b1540e216843b190d17063b785c0888f17742ec866d088d540627983fa8b8705fc2e154ff8bb2176c07a84da914b21f445254fd8dc60b8aa7dc7d307b105563128154a9f3207c10354f78f961792a7ac7710c361a1277ec1e91df9201e0438806a9e7016ca795261a4c208e2a79c64b082553c6398854ea9df17fc2fb8664a9cb106c75353fb8e9e056c5e893fb06dd4ffe0ab93b727fe49caa28c62328a13ae675c841b1d6d50460ab9411276d538e813900308c6404205cc68d01721162a6fd14b226611b47ad54d98de61bbc3dc54d78e5a1ee43798550817302e494354cd968218fc9f6805b0d9d35f66be82d6a97b190411b547d8dd21b9c3dc547184d64d5a994c11f024a4d7a057c0af26512d861c68b608ffb079405487cd0d2612d43fe41a5834a02240264b21a8e22c844e082c7167551e632387b8a20b50943335101a20244143b79106a8e351c416982c9136951c658c82cb1371504e0ba82bd0d56504a40ecb3d13860b4c5ad42bf83f60afa1e8c53b103a14ca06dc1e50f9a036c1e85461806e081494b8114a84b09b49bfc6410cbd0f3e300865e81af079406b937f079d505630093ec8a33146488f914d0a363f2a9f8c315061a1bb417b53df882a015494053c5a23e10dc7574a89837e071c04f8c691512049405853c38b961e3a9d7ceaf08d23aa29d1c7ab0f3e1b229b8d4b305311fae1d7878e8d2f196c32e92f08c1b183434b411d8c4a141407a945a822f03343f580668007047400181168cc718fc331535d84a6350246cc66d28c11ae622186930f7e1a042d387490d722364431888f0b0206cc242533d95662af41648ab6a54b03d4079915e9f130fa47c44d3b87122c4a4d4c9a91a752e463e587c1180d2d465c88b5085d7188c17546178c4a185a7dfc19d1f7d47e6396933ca3671f14a3c50378ea250926ddc7d32549350630f8c0a87331d6c1cc4d0f8e6a36ea52ac64b1a1d15e62ec857891f30e7447c421781ea085a263c4c727bd19163228d40891f123c52a5023859e0b2458d4f898c86183a7bbd3af256930367c48c0d08e211e422f8f769edb408c7b6847108f23da27b6cf6d08fe4682811d1b3234a11cc7b84f8f8e7e1d048a84977925a157c4bb4c21a06e143c2888fd0981b3034230847323f130367bf845d1f1d12b6a2283628957308425684a309563032619c08306ea04240b84b2996524d7428884f72045308625684a318412e0e1608b82894712b425b84a318654d9e0e285968b1f02142c78170a6232c5c55983871631146628c8fd10a2a3f1228cc5190a2e44925c3c2c1059e2e1a1d2c3a527c547d636180e4a1a30ebc9a94bc786a62aa25a5c387178d093e5a5824f04b609048674cef8c8a08ca5fac28514792e465fa82c1059e2e4256acad518011af63e593670d792c7658e8cee96a32d4459c503d946228ac1648a2495172a2c56d4c838f96320c2f2503b85fa0d027a9ceb304b6416a746d3111ea62db2121c24321a2429c1208f2a848740ec73c82431d1940ee12d903c9d1714ec5364d0ba7022a2e46d8a8a8ce301cc3384b4b9d1239d41218f24849f42841279038963b40ec7458d0a927f2c7459b82c9169524768fa83628ab3247449f855912814b960178324a07b40f412790a69cfb095c73e4967862a259c18752a3862a47d61958312a36b188c8a951b18c324952897d2eb08ba11c478946178c3a185c85350cb8c32187c3129214a13b191411a5091a13a119484850b78db21c2281bd1250a263f127dfc03d0a422e32677cfbf1d6233bc7324fbf9f7e4b948184fbf84b6090485b4d359d6209647324cef84b6090c73e4c3d8dae1c22613cc27087610b47524c279d5610d488d4c1d875e253c9a94c0f8f561e8c1d7894f0f112ffe1628a3a97eb2ffc1628b7896a32d541648b1e93fb01244fe42a78f561e8c3c482a70e1e2942317c7cb0c5d2d3e5a8855b0ada2d3a5f5c6a325be51f25dccbb927e12f5e5eb856d17bf15bc5194bd7945e15cc5ab4bbb8cae19546134bb99772093c12d90369773426c12090ca976719b486b46f78dee53325d0c0371ca12e6630f8204970b18748444b67a24644bc20f8eb296cb2d94758843522412d9621f84331d4926be22f84712231078e4d781e294230d54540498f9422263a0f1c1e3282928461aa8a1094af1ec432192a92825253e38b8a6c914322844a7835514ad2d860ac85a3118129b667f8c3d14d92b6e3e683d295ab2fd42af8a7294a70d241aa8a5295171f3435e4a6d94da2aa24b3c1010259249e4b38571124d248e49185730ada29ca536c567152127de46d938084570d7c985822a93b70a1c04b829a935f078c0f081db143926a64d48389071a2b6a4d4cbd7070e2c3a0b1c28502c60e741c041858e96055c0c24997850a0e7c14c499381120a5a0c2c1850ef5263e56a8347144125a614283970531217e5da885f276d2596a0b85d0929f22845dc492994ca0d1c5d0492582d251c2491d3c314ed24864908389071a2b7a490cb15070e2f7248fca95068e)) (q (ReplayFast.packedGroup 6 0x52e40508a8525ee310c25f85b3153a047c2f28efd026a1cac459834310a20ca41864395872a247c5104395956206bc53b838d155216dc06c80b5250e09e43e0939713b229949db885d10ae203c47a88a3272211e454241ed89961a320d7c1af003a26820d7cab115520e5453281af115e22c442b880b03da28842db838b02ae4edc45f827901120e8414e41af955203640d781ed144106be55885b7176a4c5c25088d71559058e37882f681b32aa40d78ab102c623e406c41638e4a0e1438683a114ed03663508aad0d562a3425887cb0f460eac2f288b511761fe4437816301b229da0b1c1af15621c943508aad0f564e045db83891442058c53240d9835e2ac439286a1155a1aac54684b10f4619a498a8a21134227644c980d8875707740f48a2126ca29da0d7c729144216c41d586a1155a1aac54684b10f961e8c34785c915462a140d78bcb14c906be221874f02b62f442c0889f035e223424243ab8e522884392838507561c3453b472983ba1c943508aad0d562a3425887cb0f561e8c49b89330e52179445d886f119e29dc9c08385269a23c43c486ed13ae1aa2467c6a1155a1aac54684b103ba1f2c39485e5116a1fe439294270752268406c8089053d1ca62da8a848e4b1c946078ab08e4b1a8455687a30e4a268416982d114ee4e6c51947258d422ab43928a33059e3252392c6a1155a1aac54684b1131e28844ec8c8d176a22ec43788b1118a202c45785b703ba1f2c2ee868f054224d41118a590e4a29941ca8a77071a23a44678397052d1c9642b85b70e96055c9db838b27fa4e4494283230e4a1ca45d549d984f20a1442f8a64931f1a8455687a30cd229dc16994cb134123564d082d305a229dc6dd8a328e1b2aa43558a8d0d422ab4258868f128e4ddc6858aa9150a1a845568681156216c63d587a30b3a24dc49988d50f1a1c341d98a950b62288247cc5b315090f261ca8a77059e0b34556933713410e9e5428a8d155216cc3e085e5115e226c1e48a7703db07b41d3933927aa2ab4168836114650f262d982d3058e2ab452583c911f229945e88aa30b8e29b247cc60902c50f26350893712660f245329395073a06fc93580a111f10f261c483ad23b1059629d8b630a6d014654284bd14ee07a40b294f71162231440586ad07920b2452588cf123e263c81184cd00a22a943d58c0f17ea2ac44ec8a64954b02d49cb8aa5250d408e355932d272e2a9613c8a6510be5314558491f816a50ea467ca770112027c4c783b19146233c5328aa3072e2a920b2ca770b3a16b42d985b52936247c558898f02ca04a41d881eb034d3dfe286850b1fa139f663c8c75048e34426e2c1c506fd167e2cf84430b0317949f78580912b119444a4dc1870e4e0c0ab941e9b6b1f541ec4db18eb64b3a110c4bf044136ae1d494fa93b31efc4ec4cb38faa32ca6cec23f04823a826c7ce7d215911de23b84751efd35d630c82029abf1ea41bf4b8397062cd45ba82c517c92e0e8118b83168d352e238920a9a4b0d4c6924d19955a0d4460246618c0a17f43304cc18bea1052642c5ff28990afe0fe82be91c32c0452a8d0e90b318a499340f79abe31e4642824711c203dc0268299060a370468c861f01ee0a64470804d028e35d46a5866f1abe54e463c8d8f0632080c40f830b106603ac6e2828100122162470d30901ef357c07b8cc111c2033464248e191c2357c63c823d1a31328e30f8d331a81238607b8cc1078a0f046e68dab1b8234646a080330d17328c41340f79b820f141e08dcd1b5619b41f18d5f18f2022414a81471b3a34640268d75047a187c101881f105203ac470868b08d236d4642802d1f7e36c437180f68d17357c63c823d1b82187c101882311960f041df8c530d160b243b287751b6a0674a3b838b177923866af8c791a3208f414a8d9d1b82187c101882311960f141e08dcd1b5619b498888e10d154c466af8c791a3208f414a8d9d0112370430f820310462104026803d29aa17dc2ff807b078a0f046e68dab04160efc2348db5033a4c440518271018a0b64356865e81ef03ec07b94fcaa77122422c553998f20a8c6a5520b87de23f4239846f1f394086810851109f6482a60ac66f0d152bbe5778c150b6e304261ec17309e6046a3f4c6230fd230f2a9bc0f50a0e137e36b84deaa6b00fc051416982d2043a667cccf040954ce3ea86c8a677295406094f295132a2499d552f8602220aa87c63f081d543637585230e350fa6294947282db05b41f45401a8021de2a81c8830dee4a729d9c779276634fa992c4972a624a025d6d2cb006e03cc99248cd82de1d841bf4493919a1d0a1f4c1690049039e07384210876322a073c0e7087218fca8640e781ce543c1f4841281cf311c073952d09c629b2073c0e7188d0fa600788872a05039ea9684a12a5e039c3d887ab09262eb42a640e787d2543c2eb84a12a064a540738bef0976280c2b9899caa5324b42b9898087d31284a97840b07d254b4a87854d0f521cb4a98928108a2183c00a88872a521284a97950f0a9a54b422883e90bae54744c085d70ae624b2a98c1c7092a166aa97c54b0a9207343d8849caa5754ac627552d8bb2175c62785d90bae54ae2b98aa0aa5310e42168dbcaa4f071c2cd47598eb21d7430744ff8c4613fc3b98c3caa4b02dc24e552380820ffaa90c08508b5) (ReplayFast.packedGroup 6 0x14f40ba853f22b10ea623f83eb09f20ea21f5c6410cbe11fc006846d22b635e407b847922ba19040fd83eb0d8a1b0c26c860f28fa13e48b344d988fe0034236915b011219ec14d43a588fe00348b1864102d204442f885eb0da21b5c1d2916720be199432f871b04761ab43b28d931a81024e006847f1d6e00a4049823b04d6417c87a915526ba033440f882711221fb426e80072985024e0499356842b08dc99f8053250d024e006847f01263ada0b4c47f001a3adc23f800d09024584290915f0a5a459c36b84f308f24574236915b08524564a4384890c7e43845a094f3081e005c85e853d08ae15d426c889921ea20ec0ad409388fe003423c915d08da456c10a808b88524562006c48108da00340b480930852022a049c0931c9606b42958629231905a6213808b801a11e42368481011605a402f918128fe3f620b4cfd528fe45b2045d17728fe3f5a02fc2150912221c0078011293e104a006c47908da0034008808b00be221c314916f230608548bc405f890211b423c805f001a0044045816909e600c4443862b0b62172410a91850b3e41922e4c4f30b92167c83045b180621a0c83144df8dae51420b4c88702d214748b5917f042a45d20b4c1692301022e2f384df00be022c28e800d002213cc01884270b621b5c386c8e30ae651422f3c4291ccd16c693f918889bf017c045852907cf10a476343c98c56221a045c48108523b02006c05f08f211b4240808b0bfe0f24006851d22ee46042d884de801b022c2ff846d07ce00348ba85e722d616c62d892888bcf10a41e4400d8792022c2fb85ff00be11b4240800d110e003c21485c9082612248bb852922f917268b6852922e100361e4814d01ea022c02f84f3006211b436b86370b92418c830867b208207dc035800c8b9317dc2ff888720c616c600785818912104a1f3c3c900be13cc23c917f01ea0f9a006c3e5009614fc006889909b90f2602f8481011617dc760851d0a523afc00588868117017c240808b07923b0428e8ebe8793022c02f85810a3a12042368479079245d422c8489085245aa2c0c48108da11e404583c922ee116424484de89fb0234001408b88f211b4240808b22ee460422c84891d82137e214916c8763179c26f408b80be14a407a808b09e611e4443800b07620f9e832814d0c6d0ec602f85290116221c005842908da0ec427e917d2a7645c21d8d0632a764182045c47908da18ac314808b22fa46148ca82150b91022e02f862908f211b4240808b07920ec428e918d084e05a21d8c62922ea462410a858082d345dc10a916c81170f9c02f83f70bfa05a401280450c5213cc23c846d0116418c83282150b61022e07a83e5006207cc45c8ad10116207a0b4c05f0c5218ac2fa84f3006211b424083b102d245d483191790d0745f42cfc6d70e7651420b4c01901da044422d857502d204e420a85b10b3e18368ca85c9884e45c22d8d067084e41822cfc8b9103e224426f91890b03109c8b543b18a3a13a422d917680bf017c00983fa80bf167c2c083b10222022498083f928e60fec02f843f231116062d88581076211b41d59301087e45e22d8c3b1090210fc980918c8b3f160423684810a2613ec2cf85b1075651cc8be45b1a8e646422cfd473231516062fc83f8879346048b98b6322fd0ec6236848101250eae2c184ee81270fe41fd85f71d823aec008809316c63afa1d2c3a50752465482191628753189c3149166874b3f6c3138fdc86530d1c1648a8a8387055c1c58186835f06bc4e282d3167d06be16782d113dd056e1518b6c81b3069ca3381a280a30ca455681af11aa070c1948aad035e24dc49980b507624f840288a77059e28cc38a8bd280a3036405a928704f201440d793e10f121e3c53b87450eae1d542ce8a651546056c14f8089013e28849a683a5114501460e18329155a06bc06c893712661f4c53b8aa905a60b3c4d08a33016a4e5c15e8bd304460ebca62871500a1070e1948aad035e03640e187d314ee2aa416982cf134228cc05a9397057a088c1d794c50e1e014604f8a8500a21e3c51084bd0b3a4d3477e41c3835e1d441948aad01b20f141d589a105a629dc1d483db03861e221d5c0d9016a0af410583c5035e1d442fc86010652197c1d5878907630ebc0d743ab8c1a51f21d3c5e127b50e96a0d8808865306bc3e8936906520ebc1d38641053e0eac53b931d074a36aca4a835d046d0eae1948a33079229940d787d126d20e9c32083ab0e2a43443aa8aa302b64f9c542874509420b344d084cb1552251c54687cf0b3d0e9e0d783af065228cc9ad86cf074e26821d5c1af06521f443329368874f0b340df93d514ed0e5630085f90cc9070e0e1947c865306bc3e893690cba24dc4998329206e2f4a194c1af27ce02d406084ce835f2ac455481af14ee0e544d08329144216dc1c683a701822a342598bb51162202c9a783b0874f16dc06c9287272a09e453293ff15090ca60d78a77072a26841668a33128e2aa455880d9126e05cc19481bf057a4e541128a650e960e241d694b9032e064c0508a85188612fc2d980ed25ea41e47f9868328c10ca60d78a77072a26841668a3315620ca41ca89a11552030454684b3035e29dc4a38ab1099e0e9a194c94715521f0406c83c5126e24cc15e9287272a082c1118225050e299452c8389075a))) (q (q (ReplayFast.packedGroup 6 0x7fc0fd81fd05a61f340f290f721b242c418ec36906d60c7418f92d6899307ec0fe929e896b1d240fd81fd253e1d2415f8b8b096a13242588919096625ca264c1fb047619845dc44b58e922e2c0fd897f122e0b4497684b18e920afc25a84b1122d12d63a482bf099212d44b844b189622452408c3530ca617ca15fc0c10d560afa3a4c779129225343a483af12a91d264a88385129624e447d8945072e250ca0680891146202c40888670e920d0c4384021929600824a8c94b127216d44a64021804250324a5c3ad0ef123ee1d0877983fa0a623a4c5b70f8223ec0ff838d12a221b44078b6102220c4437d87490ef2252c3a58761128525461c681ff12a2250c3b0894b0e921bec1cb830e92a335ec1c6874b0ef21cfc4a8476182de1d825b0c38d0b6e07745fa8b611182250c4a581530ec1363e0eb85b7029e4b62544c92f15110d3605b834c9af3067469dc07d273934de7bf8fca964344ec8a18fc911c6414a45fcb21117e10b46f94b21917e3bb42108ef0917f10a421d843523d11d860ff81fd0ec20e0a3bdc5b70ef5167e2cf8b209103166c2ca87550ba920b67ab911908fe44da2f3c5e7110222fa1e6c96b079917ce3e685f2903b207441649dd93ba4e5a699cd9d1b1d214e42988209a3f1d5c1cf93529a2f452c44a913298df31bc90691fb08da3e023fdc7fb23aa472c23191e099eb303c3644c95872e0b9c18644c785a2131a63dc2231f0d2fd61c5935897e340747ff84fb240d2f9616788fe89eb13d47fe42e58dc60b924c1c4cd09aa24de05b849e8d7f1f3416486be925f24bc2b785731305110e22192b6925f24dc2b6892e8e931d243e1877897b750743dd4bd183961ee25e5c6251b4d0b9607d836705ca49ec9954bab8bb6176427046e18c4a1b825c3c02d0c3e34cc102433b85ce0cec19c87a91b891e1629b87850a6518e61d08db4825f18e40974b778f521e225bac7170f1d2d561998236966b02240e14b1b883638d256ec46524552aee3ea939a954b0a1414b4aa3838a06f40d34a9da41e3bd421591ec8d7b030492f44bd897a1a0435e4a8d87420d746da4a598ada26fa51bcd37062927d663d8d1693df4cec94349e58b7a2bca4ecd3b7283a35ea4ebc56f14f122fe45f8b4692cb25942ea45c98b922dd416189e493a30c9468f49bba9b213ba476c8ed137523be4778b54939b0b9c1a0499f89961b2a4c9ce1908fe33524c7c47f08ce37924a3c5b703ba4bd21b9c67906e60a4a49ac43301ed24ce23f923691f30bdc18648ef937e0b2c58f48ed966a0b1c58d40c3a7ee030a46aca2505962622467c6eb062522fe35685e705a626ea40ec81d05a20b3c4c8482d905a28c245dc305053d227e91d889f15ba0e345ed489f870e34ea446c47108be41fa15cd40528160ae2440c2cf059a27d22f3c9e50bce2cd243fc9b1058e2b2a437c3ad06250ae634682b890770a2414c482d933e0b3453a481d931228ac1698a308d6f1bac2774617a196185c843861321091ad635a86b719e91ad690086b52429202640e880905a20b3c4f64809940e0b3460247f9a80a1a323f0cabb157e15c450646b18d6252d23edc4e70a6d1f4e59182cb13851d46802850b1ffd1d3ea7589f48e8b0a8c337821f000a0a02394c47108be47da392c5830ba11c8e5c38b77058a2fc235cc5d50ba21a0e2c185368b6324942e8409180da02422cfc8ed0b62167a2f3c2d117c9172616682c1139916c616182c113d5167e4e882cd16f5162617488828a7f23bc18643a387464ce226cc0992759129e350801a89170a7c03d829882ef05dc078811a828b051407787e4842f13ec10b4455816a0af2204ca3707f50f8605b869f09964a020adc4a70d7101c63e89368809f1cd48e8400d801a11fc87a83e1217a013c038872120bd01c6027847f08f200348ae846d22b6207c419815b21c2521c03843e1809e11b423f800d22b611e41f0915c87d7116c0b4882c87c307d4038c42722b1013e23f800d009e42f4236915b08f245740fa8070875319dc2c4845a83eb1224a794169900e4cb422b407187d64562027c47f001a05a48ac804f075201c4870846d22b612048b0867b010e2d8c8af84830c7243d482f823d1a82207c3ed853f081101c623f8479001a4574236915b0752122c241816922b2013c31c83e103ea01c47e9803122c603dc6bc848122c201ac26c86c521ea056c41c887f0fc2102407692a50a7a160c22a44d988fe00340b4915922c643d40ad82a3106a4a0c0fc823b0ccd1156a6c84f0875311fc006816922b2003423f846d22b61a34870806b009e0f840fa80711fa600c48b1848122c243d40ad82a3107220d43f09283254a07e42c1823b29de11520b4c00d08fe11e48ae846d22b612240b4407188fe00348b1847922ba11b48ad8071217a0ea426c915909122d0400b845681030204246845689b311fc00683eb88523ada1d4c00d08fe11e48ae848122c211b48ad858322be0ea4241848922b218e4027853f0812220441492b520bd0ea623f800d08da456c04483a58d1a0a6a0b4c47f08f200348ae846d22b61a3426684cf21c21ab406290f50546056c41a883f05b208f482f40938c0217e432f407188fe00348b1816908f2457407b8d7909024584236915b0c82024c8af858300e21c8c2fc94d90d8a197a049c47f001a458c1d283a90126) (ReplayFast.packedGroup 6 0x132c9484b61826e043a5afc94328451d76228875d2a4e127a57bcaf704a609547964b1f8c4a3912584c05700a6074a4f7c1c725f249bc351849c8c8b19144f78a5495ef41748a8825b1d6910f61af843c88b3116422b86770b2d2bc615a94628dd31ba40a8814d1f551ba6734814f1c851b9e38d83cf0dce1ba436186c50f710f3e1e7871a929b187c10145e18bc22532321c5e10c85030e2f080c2937717844dd41638bc2058a563c5e129ad2afe2f093f695131784a6c4a518bc251f250ac5e124c110762f0841c93e3178456346f18bc21bc248dc5e11235041e2f08106930b17849ec43fd8bc20ff24c0c5e126911e462f0879092ff1784966497d8bc24a323dcc5e10f71074e2f081d2884b0d0c2128b5f1a6925ee0ab874b280125e62f0894d0825168658485a092ef0e3477e4975a57a4aca4b9d2b500664c8a2f0c5e1188d02b613580ac92e326744cc8557134105e643e889102f125be01682570fd1105e31f841692db00cca2849638c4642da4b0c203104a208c46188cb0e1217c4987495f8ca2195455f45a18b462bdc2d08af08b47168c2db8c1e8bf70fec1fc800f0bf523fe2d988fe84b3096412b8e0092bb1f443664407880e284c1c48a1492b70c1ca9745618ac215a4540493d8fa224f24acc3ad151124f649e86cc91bb0b1c1668b1e8f3b2954580450581ea141426e45158c42145423d876f0f3a23724abc481224525562d5857e92a3138c2a546998d32110a0d2c1c9038206924a6c05913e1252e04692e69217474c23491de915b116c33b878c913b02fc01247cf81420264487468b9bae4d0a2bfc1590afe22746bd460594aa126ca794379819a00b4345935c869b0004003811883971814320863f00ba00920c1c65d0cb64f2c36286c3039609ac0c1803d279612840dd834d031603fc03c81c7038a054c088808928ae0c241828779053225440f1802504f21a341bc828d00ba228c8688171081e15042c9859d115a1f3c4eb48ad9352242a3e7c7c11f2615b45754183838e072c1358343007a0224088807901fe062c9e5936d0d861b1425081bb069a196c32e81c502a6031435683c7115a4aec0f18309060a13cc3bc829912a200943468379051a017445190d102e215042c9859d0f9e1f0c4aa83c71352252c474894d10da203c0c181428f9f0c9c3e789559f2650fa456c40f115a02cc012495180f207240e381c50ef20a64012860f06f201741d3840e929b2534839907520f64b94735494d929a3b6c84489fc929b00ec21a8c5f1dd1252e740843521810de63ac837902e1072e01e807901fe4f2c36186c503760d3432e934b004a09b4a798229039525263aa8788839703fc0c592bb007a01e40e581c9038a311ca1b854b1286149c2718949072e05c24a4c299061e0a340b144bd8b6612f24a2c3b30355190e3219478925f24bca034759925e1d624a1c92f2a3905b6497816c82c324bc0b04697925e1a5a4a0c92f26510a9e49782a6845724bc115493d925e53b221ec92f087924ee4978c42816324bc0584939925e2f4a493c92f28a9246e49792d08d5324bc3544919925e4e9a48bc92f14a10a464978290922b24bc92b4791925e1e42489c92f25e124464979276921f24bc93c4025925e0092307c92f0c1d242e6018ae728222f022f4c76f0bd1242601b88fb8db25142456c8ad0ada15544bd48ad92ee2602451c1c917a10e0e2fc83828887169c22146bf8d2a1afa438c4a11a95213e11e8d9c894b1d542524155807605523fec2d30ff9182e03d8e6285e7182c179476192da39f23a4c03311591cae3ea92c88d271f3c5c840e781ce33f2330c0e71b5d15e60738c928993039c6f844b581ce37ba259c0e71a4512c60738ccc890b039c6fa444181ce3752200c0e71bd90f760738df6814b24bc15080a526bd06161c58184870718049dc436b8b564a821b4c3ef225d0d9e5f595248227075c08942f38e5e0bca18fc347109d0c7669990312092092c732431ba2ca00347b041e98c9e17ca0f3c4691de904d601a945e814b1d240fd81fd191a02943a482bf0992134a052c74906d202945c584b10ec212cc2648918814b0da425a8749026a07fc0fd81fd17161bd494f82b712161ec434787a30f56246405281c7037e4dac1c183dd0f96244c0f48911121e175c33081e7075e246c18d83ad12110c6e3a581e90776175c0ab8bb50b6e22bc77e88570fce0c6c1b641e7877607fc0fd81fd22ae439418e90c2826b04d425a874903f607f437a82b70f4606fc0f3942b1279079e3a48369026a249c37a81fd03f60adc0df9428826b0da42eb8749057e07ec0fe8693026a079c06d86f5056e1ec434780a526d60c7c4ab41e78e920da4349813505a607fc0fe90f706ce436209ac1fd0ec213241b580a903ce07ec0fe86f5056e1ec434787ab038e07349b5895b026a0d244c241358f9e0edc4388efd10da16744478487090a1004220854f0b3225e44be872b026a15e2349c74906d21a4c0ff81fb03fa1bd494f82b70f564e844b04761857e07ec0fe929f12e51a4e15f81ff05a619849bb80db12ba1d844b785a30b4224ec963897481b70b4c06d466183fa0dae1c2829886d31d2415f8971096a2504264897f0d2617740ff81fb03fa2e2c37a82b7122e12c43d887a30f5602940e381bf26d60e0c4ac895f063e0f744b1431f8776)) (q (ReplayFast.packedGroup 6 0x17444b2886910da4e94271871d11d6203c0a981830a6e061c37d87431619294e725952901c649bc2bf826b013e4db4182830714a6132c1bf865b01be311c53692810b0e25e2529d347194622fc74586b912ca0f84a8740e3a4de15fc135935b0cba196c72580e51faa32e48fa84a109961b1414d829f281a0d0c1b08305075a0c1c1cb8a532602221c007801116821694941895101c6152a529ca6d0a7641fc29b85d10c1e138c941457fa4de4a2452940e389ae038c61187ad1869038e83e85731556287455080e30afd4a2e3c789490b9d432e50e855d15fd392e9378e4b183b0ebc67a87790d2e30723dad463002e1ed21bfc0891be24db402642f5851a0bd41bf4e4ba4de4a448658e4aa507181c33c927ba2ae1ee289dd13b1b99392e14c809d012e027c9f187790686311c536890f23f24a2c25084cb0d1a4a0c32d865d04d64db436286c30c1e19e4146928d24f607240c188a30b3a392c9405283968a4a0c138528b94da311c8fc93e30ef21b2c9e594c70cb6180c30783e1051a4a2c94652a1988e4a7e487854ca523432c14f528d988e29b493d859d0b42138c2ca527b8ade15b493d8a76a51715bc53d5281813a025c4878f6b0166152c0858918a197432c937928926da027c1829280a17b245c85e5289813a025c4cf8b4504e207ec941d4f3286d432e9378a5301ca132c2508cb918e209ac9ad865d0cb60a6ca06838506860d84a5c839728721a3453691f90c1e19e49d285a11dfa15bc5388a6b219628ea529c0e5099632e49378b4514a609c24b9c46d12e54a061838e6319fd0e6e1cd9370a4f7248477e5279a4f238dc2328e3ea4f311fc2338f12a16b3a2475790b50482415a2b2d42d0ac949de0838918a4df515c1b1526b870e288a930c2532141497e2d985b515d941062b790408acb50cc2b28aeea4af1a5c3dc523ba9e618fc687840ea43b0b743dd5213a7322d021d3c3a70f71483616c921d04010e6e3e8839b0eae4d4c3c682fd0e2e04cc0b785cea067213c8248e69048e40ca73fc7d10f1925d623289749a671a84677484f9a66213c12982511cfd40e6042845692ff25fc17b409b8ee23c7a04ac09501360092744d0391d1208f473a520b823e049401250658f524192125cee7084e3b7211fcc792416092c11f8c74a41731e464082411a29481e6c992b08f3b1e7402741798a0205e28fdc3c3122200940e98109068147960b69520a3c346e412d906ca083410453950b1a16245228ecc43f1d4d41be4be812c8b0f14ec29b81910b0e1742212c42520dd4756265916ca1633abc215912a958f2b1ca78860e96871cb44bf47318e621932516c1392161157e5a48a2d0abe2d0a8e8c9071d4946d61748b6090b700b442d519b88be3e328ccc91106c545fe2fa86010e35422e8bf908b085239ca8c1c35706a22baa8c0c90f1222455a8bfc43b084239ba5e3cbc714e545ce88484351d4545be4a485d4a2db311ca2294f3009d45ae0278c46a2bf53cca22515b827e1cd44e651578c7a1cda511c407144545567328431209944ee6d88602989f3994827841f209930d66278c3517aa222c5c9512fa9e208e2872c0391f5143860948a6ca1b3187c8da4a53a9e651921a3d4a5068e294c5344347868e5272865ca6911162972861c14f02a23922725c5410a6525c67258970a183073434482bca17b19f430750b7a10e09b2858c4e70a9540e6129824720712e167898f2708c63be2523ca47271e2e4a3bbd3570eed18863108625170a42aa814c733205142b603e849ea10f190450a507f94a22a2429b507b856a09b283cc2f9060a043a839c735087937ce31f94f092ff0f043dc897f1be5419e3d981cf0a9d419633e8942a0c7048c0125061a0c23be42168f1ca0c310d421d9202a0bf4a2c48150238f52408a820c55514dd40ee2ae8c44a04719f43974e61a10639827f9cd0f188d3f666868fd7910605d267ac7d119e93f560e081d101c13e5e58e8bd69f273dac55f81709f0f00fc2fb88869ed7037c06e81d29e6f0cfc17c83409d7f05945364b5996b228d24c0c981046d3a060f883630662074a6f9c75b0c1d0e9e1d387310c1d2e9e5d38df31801050637c810709ca05022a2c54503a539f654485349cc714ec29b85d109c6311a725d333029e389a722cf711ed611a47b74971a66638ba1a3c34712e138d6a57901097473cd479e84651e6d25c61a78ba28e671444289850d24251cbe399872f0c1d086610c89708cef19dc3dc4e19825251ea6fbc43f084e38d26fac6970f1937ce1a78a72977301645dc4dd79bae1d0439f91e49be31e9c3db86c89bdf139c0874ded829a3b5a6ebd19b0e764662634cc7118d12d563248b549bab1de43e882a70d9137161058c7903a6244450a4dbb9cf210d48434daf88ca41ca6d3c1c7034f06fc0d34d9d832e063c0e94d7194a21bc41894d4b81da1a1a17ac2f50c1d34d62798a6c9a470d7c6864cfd930208e2666c10100491fbe3f792ca998b1d642c94ca38f421ec436649e98cda33124e7c9cf058227a2649c66506c618f481d4c5f8c462fe2621c90f0a9502460198090983f19b46514beb8cda35c25e9c55d18911b1e3ac859882f303d40bf803102f21b1a4b9c06d12e52f4617c829e82d705ac0b380249773151c9fa49af8a4651ca1a3c34706aa2eba22ecf97135e44dc22e91229723) (q (ReplayFast.packedGroup 6 0x23f44388476979b0e241c6838717992bae1cb909688ef11dc90884791ef5222e5f68b7d17f6222c5e241a392422baa0ccc1c5034506460cc819103a52ffe6218c46977725446234ba38f62249a5cfc19729292d263bc819b2a3d2d1e3d89022949340f45a38a49058229d22bfc025020b04142bf4b47859e2ffa59dcb9f16752b0e5d18e3508da11fc7fc43ab96c6181c1d54957878624442ef81d302be174246acbbb168e19445a443d18ba20f42339c67308b511f623e8f5512ae447a23ec8d508f611f47af48d5a29611fc7ad482d958620b2341c8d5146119de341853a8ce719cc33b4981a8ca51143d087a913012b1e23c845f1f151b063608ac688c332cc67e84611ebd33f623c845f1ead32ce7ac913108da4502230c461226d2e7e32b8b9f18092cee5cf8b3a987f28ac2b98b3c986b1e5c9da4c1d8baa50c42e84c01a0ce0e9a5f4c2b915952b0e56193dd1ebd2b8e13e8ae304012b0e2328be8957b2af456182cf26792fa62368f54978f0dd45c5d4c905ed2bf61448b8a927f24fc5188bc7167524fe6928d188e471c8c49f4ae3806600dc79a4ad9893e2b2e40388cd1b992af65658ae887132b6457e838915c5281e7bf8d370a2645324afc95f1622195c55e47d3940e1f4a5cbcf8f22061cec8834a07940e0b1416889d2940f2e5c1618a068fa71f4c5ad4bc786aa2d6a5d3d41912752e7e32a865116792b2e99e82c115952b0e99e82c515852e462db8aae971708bc3074afb860e0a7a497c61904aa35f2194c3a106c5068e0de81a283c30784194411784a6045a2d1c5b50b451bd637a892e8ea316fc3a843838c0e0e0a49cca871271245654389148ebb1a8c3ae4a879716008249ec5830a3a17dc22d801f0bf213ba493c92d286d0ca634a83288f8300cc6be4117805a045a3bdc7c10ef523b61c594108ea30e2c9ff45c9a616249a153c779054d061e2b2818715f50bd62e488ec82cf059c17a42f38a120bca399c7330ea10f86a35828d254d0cf605c802121790bce2879028830702e4010893c8173060c05c91d5279602e40c182f30d961824651877701720f8404e8097150e1de4488818306821904350941912760cf4313831316c3048c5364a8787c2060c17980b9052a4de43bbc79d188d0cf605c818307c2027404b833d0ef23074350941912761ddc30749cd88f644f2363cbe90b6e2b8219ec33d26162442275c6c709d5267e2cd85990a3a17524a1c5ff0b491dde9ba86f906122d82265c7770cc90f8607284cb0172060c8b6433f8a62154a0c1c18305e62e7c05c899f0996328c1f08943067e2954996828700b607fc4e681830996039252dca5b1ebe4dcc7ac4a5b94b6446c23f914094b711e42399122939b0274493433f8c7e0cfc687813b0829250e195832d280a3cdc4e68dcd0531060e05c8a5b0306250a4a4cecf04a641aa4a1ca5b0172250c04b81ff013a24445a2894894b7250c17980b906564d6c52d94ef05ce0be49b84a5b81720cac1798f969293457c19f437185360dc414f49438172457c05c8bd11fe523e61a9835114951b1e5e3835106ae3002275cb3916ae0d5451742f381720d7c179441d8f7a4eca179c41d01724d2c04e809705e613ac32e89170cb6183c48883c3087a09b43d087a9066e328c1148b9101be03747b5891912fa05b418692fb052a19f2275c09d012e4d2c48883c30d9609d45a28f6b04520cf40848918883b039426580b904ee060e91d944481c7166c28e86c6817302e420e84eb012e0274071934b206e09dc49e83af0cb6197406f80dd04da0a643078939051a08e46e28019030623e2450d36d04ed1cb6214919c89d7531420ec0e301724d2c20e8097013a311c48788a10cba196c136820b18f213ac3d087b119461cb45c880dd1ed624e4a798183047200644a1816f12a2058c37383109287025c04e890f1ed6037c4a187b1013e40e47c9828d20c913ae04e8097253e508c02d8d0d123202d42758938883b039426588a105361a3413c80b901c609b4a7986c5094232e47ea8c7123ea4d2c32e8c4714da51944a88ac70f5230741468cfd001e107444385d107da2fbc2b78a86925b50242b9856d1259228605c80e304ed0d261a48a5a8e8722845d345b9830e2c3c2dc8afa8173038c659834501721d0c61f8c35013e1f441e2937927ce4cdc9ad829501be52f43208d1d26ae006431389491f2530fea6280b98e8630fc9ad94bd0032190405c9379052a4cdc35083c501c6392c362866502c6189c1874e4b817230fc9ad92751716027404b8ca3286d30fe61a80e319660d1248fc46523550bd63bc82f5070115fe08481d283db0d44203857e81731d0c0728fd50d8a02e43148887053e0a6c9ab866500224d6c1b989f08173038c659874301ca0d14a7784cb094247d46388c3526f24cdc48f80b903da4a345f74c358e86038c99f903317ad2a1e5408a5f150e217c50b4c1d85124de2529cd6b08fe32ea0f6cf6d03da3812475cec908fe3b5a3a1c0e30e3b10945eb457f86a249ac53341878b7616fc61f415382ce2462071d26f183a038c937857f0cba196c52987790532054c1e0828d0c1e36c49e581830d861b146b841538686392c937857f01c6027c1b08a53053209ac9ad89a91b9a52cc33c8779013e078c9b6809d012e02243278c4714da41f45f78327121e1fec3e188e90b3a) (ReplayFast.packedGroup 6 0xc524b0d43314391d163b88960849309243a245a38b462e3a041c083178d2b1e23a8ac68e63014c93546a78d4e1cc2470c75f11c133360ff8ccc9263008405c8930828307340a04f9381be3e4a649c62719254a0e0ec92fea0cb1ec483240e38eb2038a33ac675250537160fd8dc48dcf189c37349618c362582456c07d115906a60b081a8a5030f0c9c545478a8e074a937c14f02a2395a25fc6a9250d0d1e1a38743097e26324efc2cb13bd1e461058c790f21418e3d09062948749bc52148f991f22df2512ca2516460d5458c526f8e7e1d049225131a53e243c898422b8e5e08aa8d5c28723552e3e9f48b8ea487194478d4bfd955e287c1c68a7497032e045704ae597fa2b94576521b8856486a915c43908763b9a677c2d3273d13a600f810f09d2116a5aed2750d7a33ba24cc49b14aa126240ec8090ae620724afc95f0b7e2d727e3ce491f9a10ac7e34bfd8b5216fc5fe50eb9d56449c215913e95cb169c572509989ce41e280ad22b213243ac92187ff202949ae1598230a36708948d95263844a24ea92fc93b04714446888873b2229349e693817f19c51bce3798548a38b13a483c40a5850e029283bd1c50dc241da898c7a1226148ee5f7856d0ade2a12908ca4704320b2c4f951f5805a019a8eec4111a19475e21a91f6a22f445c21a94e4a22f3a942149116a3ab2f3411a49159a4609c22b1c56329c110469968914817b504c05e80c10821351e9e29148922b2454a7985f51a8d42ee28f947498a34c0c7524c25a0ba42ec1208eb4971f30942d48c50948f291c9318a47271e2e3a4f7c247047a39ca2e5c0dd285d12762e58a6c834f12744f781a68ff31fe46e6473d95ee42a439e8e7aa39f3bec0668f80814b029415b51b3856a24ea8d5c225004934fe69f8fcaa34b098412a8e74852f1a3414b4ffd84c209547364d3f9cb2033479c496b92d634fa7e9cfd328a63ff2268d40508aa13428d1d32d100e1af2017c02f0072390a8cfd04d2242096c75250ad831a42b22bfc20b18f207f41598225050e15fa8cec099014200927adc20b18f23d6a691cd2314a942760ba929d1a191b1e92f86c698af52a462b44998932125c05f909c922b4cb4a798915282a0ada783cf0720a644fc12d8eaaa197415c8a4825b1d5d022e21a808a832b0654865843322bf10fc77850cb832a480421a8f1a94332c441c68c5a8aab432c2b78555143133be52a823119de014c24f489d956216dc51040bb8176227289ec05309391cc62058730a05323948145131a0c61532895d17d08ce3d9a0cac43b085a10e477b418d832a06340e95107a10243141208ef08e07188c38192b0a20729dc558838d1441430e3198ccea0fb15cc50b4b5da87a2d7256dd07d15b5425e3d09096a17b194c35d4aef8ca64b820c3c18715dd42b6007950aa12f1ea43d883a68b1f042c2c7507d91b61aea831c7a90f621ecc1d348cf8dee233c277493388ce24ca5f1ca03011a2c325a5cbe316962bca061c20b18f2065c0c78b09032e063c0614cb384ae098c850459b8eb2166a4f2c56513ca309254ec3f115392616228872e8ec726143b18cb2a083447c757841f225540f62f081d312f202ec01242a78fa20a9c3664ff18fa237d2659c985196504767f89077238a04748eb440f90421864a5f434f869e2e72108c40f082217fc1084df5817200846fa50338d2e4b02814c48d03a5103609e840ca04747148e7846523b9407603b90ac97d3021c5f44ff3833a4e72206c0bf08193dee4758e2e9847171c40344b7897612dc4df4a1197c62844611491f9fe63dec23d891e9fe746948dd8463235d2d0e05c80211b9a2d0c3014f8f83b2267211fc26d047d3e2e5018f7f858e2e4a56ad04115a92a7e54f8aab0aae2ac211fc23f0e39315629b854318a93dee8d18469233d3d7e55f80a29e6f02e4010891321a128f62a2898893031a845d348e1851a28f23b1c28d0c1d1cb618794bb06291816470872d1d91151651582c7144908fe5eb823f188e29b431c839529de02e40ef93570c8208cc32486270d4225a427184e713020acc14386050d8a3cdc1d783ad0ec607c40b885450f713cde18a830f02560bdc39a8f368c0b19242718ca30e16116c3024f5b823e1e427abc2ff09152cf659e82c716453cde35094191e6d3d56128825d1ce51c2e580870a9e6f172400f893a9ddb1a8437a4e9189ca14da725d3df2a1d38d619b830c9b270a3c6214a239b260812490c9a9080e15c40d14407880e288c53c838714cd068e49081a2979b00645e64d7d9d9e05347f2400b9c56002c756485386b6214c1024d3788c644da692c0b90ccd0cee0ba833a9a3b10fc7764bb99772127a68cc63f093d12be05c84ae909f02e4267431d893a02fc9c44245a0a63aac12b90fe83bf0c74819884f0489033e06781df21fd343e4f8860e99fb18a49aa4cb3a7a2183a62ac5370a7615044b24bf3a1863a4210ac64104292606943932d039a014c9f6898097e350cc9bb46438f72190c39b4bcd802e05c4584470b9a3a153a382c97d257517ae38585eb0e092efe095906291fb05d4324d29d24ea15242a586491a39238621a841b1d9508ce470823114aa08cc09e94f090e32b6c1e991b318a9068e0d18bc507163022399cc6f0a262b0a27ad01d17e2143427a42f385e61cca1c4cbcd07122fcc1c58bbe88ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c09190b10aee257c758412381720b6c4af812324490b6e091919e83ff1ec4a3241cb852a4cb490d41238172048c0adca310ae62d6a091c6810d662b045a985a92131041627185a08167041445d82db072209ac1b0810505f61ac453693cb053202e464281ff26da2fa404f8097268e193c3bc803d02462efc05881cb0166056c20684de83ff30049a184552965056e05c84ab008a13cc310829917d24f2c11d8c2720c232643a2902312420d944b488cd03fe056a26fc0bd0c16392a1c8c2db06c204143588a6d04e20a6404f80970ef200f4091928923561064295878f09bd0b6e08286b105b609ac06e80df12fa1de41c8891890c32dbc1648bc0872302e451684cc85b7041417d86b104e2037406f897d0ef200f404b891905324a241128acb01722e8c2e5415b8406208c42080b9018a056c5fe82db0ae628620adc203104a2184062815b07220b245cd85731499056e340815b0ae6216c5c2415b940e2fb40ad8bfa940f0b241c68acc8d630c1408245b1a0762a9a082c1050d620a7a0ffd343119a1742082c1ff0d6202e414c8a07190a1de4135835f062604142d8940529660bb453e45b186260a6404f80b9190a024c9b68779047612ac97185b129660bb448c8045018a34d4310906119321d14975843514c2216a3a2d0770dc21d1490245b192d2115417b87ab181e16c2082c31301721de406e80df099a041453ec919145b10346234a0783fe1ac49b6809f0f1e190a4acc7b1126d1ac61d786b0924b14ec29b907f0ba21614271927a8d6307fc13586b1017232141d684e9280a190c2d2801124fd1ac60ff936d075a190a343cc130ae629f2321ce6314d913a690d80e48713330444341ff8c8603941c484e90c8607fa211d29f0aa507fe17c835f084607fc48a868714d907fe14c809704e24eac3c781ff016a25a48d5946b05e224e431682d527624a7c2e291a30d61108e9a382f90532025c9d581ff06c20d7c05c8925122a25642118c4329e20f824acc2d5124d24961388299012e4eac0ff80b512d246aca3582f112720b5495046b1a9e61a1a1c4c4e903fe0d8432189590712245453684dfa68e137c343d34701ca02e48758c47095625441b344df8172006ca9284ab084625442e88686871309c407281ff12b20be41b0822512320bb408684df0baa1ac450381870712443a358c0b912421ac461d44df89e624944908ea3222a412c8869111005a137a492c0b912421ac4841909300a11a962898a948d0f168484444e98626190c9d58271075a0ebc07281fb012e13a469186870baa106428e8bfe8d0f09c42748d23083209c42748d2301ca025c18983af075a4f2c9d586870d4a44b23f4c45f22651a9669180b90036549425546879a4603948758d230036549484485a1252a17dc971899f0f52249a274c31301ca0a5404b827103f64d1c1d783ad27964eac150822518c24df499680250d4a502c27489250b4245bc80a464386c2190a2bbcfc7216228b4827912900561a1c2d587e90aed4766214908ea25328b4101881f1122413c055929b21f5413e894842b228928b682c842b209d190e321809d01be09c405c84cd145a4cb414a857f062528b61af864301be037413881fb1a46476404b809d013e09c40fd8397188e29b4516890f12a23e4a8ecc299062604148e88057123144b6896842723b1467e8c990a71e5651bc92a5099a4a246347929025214200ac16f4c618f560a549be4643853e467c05a8c6104e232e463880b9053653143eb927702ea29b415a835f03f6190c8fc893907ee42648d552798d660b6293bd19f05360a2465c827103f629b4a328c4720c628b470783f7235541e65449078a33f09c4691835f05360e5c6e687b5126e486a8b7c0b90955315e62b8c028cef19dc4034bb3914605345614b478cde2eca4c2c985168d1cde2a086470dde1cda848d16f0b9d30063d187ab0f1127be4f793508f27187c3c98d4096bb10d42198e76957b27d412988a2953b424484048a3a4f23002116ca87065608b493b86f88e470a748cf45bb96ca1c8c55e8b830b762a722c8c80716b9021624f80850b22228a777c25b1ddd486e05c84cca16f42dc13b5089a47e486c78c46218c424222944c1fb00b60092912cf27244a10ac92745918b22116a909d0630aa1468e05e91a2a3f74d8c8fd51f78f4e4fe28d2c19528b222fa81cc47b0dc139b690988be9957162c81c4933926611b48fb4c7f9cda10fc8424c7598fe32ac47d8c748e0318543804b0fa34a2c3a5a8cabd170616d45a8526b8c32185430990aaa25b3ac4214912ca4c3246465c4e6f887e109c73751d183a60414041424b849610fc7c7c4292399043e0e6810f0175075e0eb8f8ea28f0a3414c4ffd88de448a7aac4711c7d190e83f86429e9347444838e6d047a3a0a14ecffd1e910a3e147829c985f3b1423d8ec083cf3be40f38eee985711ec232900c98033be4777846d1c65165600f84e7253d116622c85948aef44e48a68577228d190e62a853b0c8614da379d0630de630024a4c5d70bb617746174245848a3d544a44bc785862df258ad40f162a30aa274c5d509d216c2587d2611e49059e00f816705252c0e85d810e95e745fca3a859a8b43168c2d08af3161e169c5814297a5c60a5a58ad40f162a16d462c46438ba216143214b8f84aa0984721453f8a7e) (ReplayFast.packedGroup 6 0x356a4c7c98f07860efc1b1898f208603dc21a83451901263e18494d291b352ac14948bd8a2214247e54821817a50822a3c5470f711f7605982768e8f1d1c1a8835717891d1e532835314b91c1e24884cc8dcb4f9447846598dae1c1a306c60d0dca0e1c32c8a688dcb297c32cc56f1695183683e93408af74e4c9394531aa2a14c2218d0970a9110865758362883f108421d8ea687cf196c13b421f884a19040ef4203968209ac996938883f30c5c1ac40058c4600b412b820480033b1c4d690fb086242fc834823d232e00048be8005103e05546a091671ece4db402f860c800b00048be820320d2465c30f8431217e08f4419882b112207e48b8805f290e12248b390e3007619bc5b682811ece001400492fb199e15d410885ef0a7a13848c585832322142481c40018406465c21890bf07ce3d9c000846522ce4db48ca821f103e20ac2bd8ec6843f465c000846522ce11a48c890690c3e10c485f823d17f251fc7ee400187ce3d9c1019069232e187c21890bf047a107c0aa820522ce00049b6919511b24ab410f441f87ce3d9c8cb8823119623644c7919487cf465c834861f086242fc11e80331a82207c413882310fa1fd44658630840741a48cb861f086242fc11e82031ece00346a0882710461fd446583e722fa27a404843e7886242fc15190e3290e0f9c8b84203886242fc15190e3040645f414a8be88407465c20f91950d6610c485f8633055241a430f823d03e636346c483e30cda25d48b38203103e208c410881911961f7446c86850cb211a43a387bd0e3e464445e93b128fe1b942798fdd01ea15cca2d4203a0d2465c30f8431217e08f410149758c3e25d40aa441f9d8e4db48b389c3083e45c24e1d069086242fc9b6916702aa208c465882710f200ec15190e3232e187ca43917d295a378c35684d501be03742798d8b013e0a543828312886310c48ca843f1d8d26ee1508d2288633b1c218842922e110c67638431135b10ec8c244318862459c87d898f1ece3b1c834805f22fa0de48cb4431a1f6263c7b38ec7019a41a41298bcb104e1fd44d68431230a107c8b8805b09bd26b67b3906922fa44ac048498f931e4db48b3498f886a3b1a4afc583100d256694b8002928f251c79684331df5251e21a843f242d25163a5838b128d1276a818552876712741d98b7514d91aa6354946288470acc14c42a787660a9c3c794c5033a1e1c96e93c30ef20c4c37b80990142108a49bc02504520bda153d4c5054e189c32f863d0132028431f8926915b2fa414c41a7834e4b8a3c3c7a116ed1da63c0877d14a2343a153c0b90ed2133c1d982a68ed31da424e869f0fa21e1c1d987790f1e1e344a28627122622b431f8da7093d1da63e883b312b21da46fa893692b30ecc3c7819d053d1da60ce8768926f189c9ab8309047d244630f8a2291b7538c6158fff08d23fe207ec0fd1ed5235601994891815213e3ea93688f3b07345dc42918e5a0c3c1768377052116662a7854b0f421ea42cc89ba8e8b02cc8cc8f6a8e5f049402146bfa80a5332358c9ef25d9182e6b988a3085210d48f3846d1ee9133642784cc868b0efc1e183448bfb19bc14145bb97b62eda2d4c2c913ee1afa2c3c2c90d7e236c9bd427b931e09ec66445818c060a6a2bbc0f70dc221ea252c7170949157e1d685d28ab3480c8f9846923fd145e23d8adc879f189c1e744e98172270c05c8a5889bf18fc2c044198a2e40e2207cc791b3605746c543919a1a44f411c4375a3ba10621a0cac5135a0b1c5704333881e0802117c433086a08ba198c549188d0b6e87c8e9f04b6411a11acae5170108be20d8f04845b3d04715825b1eb907fe0ff8427087e3c220b6ce6f23b239da042c085013e0eb4634408582da021414f416d82da08b4a138642845b0214059809d0ef2025c8cc836301be037405c831325460cbc58e91fb169e1034266416d810a0c4c0b68bd1062602cc04e80dd01be025c94a82990bea17dca5983751b8a3e5a0b6c0b3017200741b192a3280a1332085c8a304b627d2042c16d0216021405983a1072e02e4062829b1b9a08b441688d51eba416489a8973229d08b605c8b83176629220ffd22908523cb20e5ce3b1f3610ac7c1416d82160214059832905f20a6c1cb8dcd19720e841d780b90fae13340e583fb02da221a0e5c3971b9a003c00894630b4a0dcc49b85ff0f721cd420a416d8bea17dc1fb85a5002e08d4027834107122562085c08501660ca41d083af072e0be405c8a8713b60a6c6388cb90fae0a2408580430c5a1cbc1a08af115fa41e45d3410b810a0e8405c83af0fae32e46388a8701660ca427494050d560ccc11787b902da17442ea810b0eb105b653680b306520a6c14484e9280a0ccc1d080b9075e1f5c35587b9045e32e46388a87021639f4307410b875e0e5c1fb9321238a2e9a042c0b306520e841d782f9013a037406f8097010a18b40b681cb016617543ce810b0b0e3daa0e5c0b3017214ec2dd8a55009e154a0b6c295150e3184646937d066608b43544085812e0274059832907420ebc1cb82f903964ec4042851d02474a74623410b8662244458e8558810b02cc0428a551f2d021605992950bfa46647b585f70c2217d427980dd017207fc085816d27520ccc90d87d70109042e7b580df062e02e496f8f9323aa03b4085804f163a)) (q (ReplayFast.packedGroup 6 0x5d420a8fbb002e015402c82411b3a028c3ee8b4e81a7001ca3f8e5b000e51fc214900680cf00b41da8204800f0a0c234863508ca483c003904324a23c94016806702a246e4182890b26261dc441288c305f6463436c89630ad61c0a033c28308d2119490780070c6a117c91f846d1f3600fc30f80d3005a410c928803f0c3e10a494a93b1244617d42fc84f30a4a019c92482050dae207c41288331122230c48091df03360a5463280a3292a43bc03484150bfa14f494e836528a60bdc8c640d39c16031406f80dd13fa25f48678429012e4a249114067847623f4127400785061194234920f08da3e6c01f902500ce0ffc792862b029a4944289800680cf0a0c234846d1f36119490780670e264942033c4f3050611a48128067029a3c92033c28308d2001c812404b9002209445c4007850611a431a803700ce187c36f918d1e4a034c00380490096516c867922304764bf44f440d3850611a431a845f08da3e6c792806708ca483c01f80d30c3e0db401b8e091c1a19b4102885b104e209440188c300061c242f581730daa1b4c39c80a300f643bc48887ff0d2a0b2c469436d818a1c348a440678c6a0a0c23684691f361dc43b391df1172209c40181450e52002400380f101e646343ce80671e49034e129914880cf22e441387ed103e20cc8ef80371c12383414a90ef0ffe17f48a482a506da094c42e806701a606e20fcc73f03f11e760a782f923711ca64828f248c6b0a0c234863521411b7e07986d90dbd1a9639f8ab08c6b0a0c23290851cee51fc1418fb108da3d34a3390a92762147484f86d701ea144c623853d0c690a0e84a872905063e34240923312660fa47c691ad24721cfc35284f30a3a25b436b92308d4b46b439f8f1102a251fc352900e8e530a0c45d82831f1a24cc2409233201e425430f879d246214747888031029a0fa491c8513117224ac31b88270012001c401872900060be40be91d28f3b102429492390e9b085c45c4729a12a07cc807917901e64f3238fc7810ba90a0e788828323ad13fe1a6885a81fb03fc07e8c6485070a0c807909527621494918852b246614bc91c84f31e221dbc016896f235a0c148e98209288e13fa141d09527620a0c38f923302e61ca438992388e5313cc3b788b9104e209440188c3000615cc2f5471f82e6519c28e81a1247248c48e9877105d64252141c283212918d626e863511310a0e788861f276213cc0a68283018a44d4386c2530b5f216c00387ee850705342d787132472187c9d884f3007e377c6f080a300d201ec45c88e321d2207c4138825104648c433788331006230c465851d05060a040019233054216fc0c089030d0a17ac8e9874d0e3e1ab43e28695075e0e842b188d28b5f1ca425085af0e1a4ec21c9c3932a6d1c9e28e93b0842f20944618827006e1b5c10b86588e1b117c39484752466519c91c851d24621b5c295900f09e6425401b870c8b5f16bc23c919a8b5f16bc7ca46a98c3e1c9a0fec1fd0d51187630e94ac8a2f11c428b45958026165225fc147123508de3d8879c84630ad43da41d783ba075a041c1090105073e11b860103f617d425f82308283073c0a049578026255a438d2d310e107b61e381ec86ff051c1bf46c1a0ce1b020d4c779035127a665991e0938707f457e498fa84a09da4b0c5b7176a217c458827910162cd414d47638cba196c3b147698cba0f041cf8d1f1bea451c3b4487b86be32523efc69f09991ece0ab9282845b38f411682531e99191e2a6854b0c8e104a3d7c02d006e395a3c9c43b08723ac23c5d4050c965082277c311146e51aa040c4f31652520c2c18607010213bc54181068bd316d42f490048ee7120c269474f8c7e197a393c46d00da35045f5866d08da23542d587928b6b397c2da8429201516d67e8902f0b6a3cfc72f8fb506f2404c02f843b203516d62f49005007e397c93f85b48bd310d472f45b5887e40b22d7c46d245916b652682c713450f9e1058c79292a014c02b8d9c85774cbc15d83e7047115de686912e867304ec19c451588f634da16fcae919de26aa0f0d4a3294e1d3a0a3c1cf0f66051c7df9402828f02243b9814701ee263c43d803b03c235b46ac8d670db214546b541e183c21dcc43d82df033617a41e283bf16a231e4105846f860a09b216fc29518f21dcc07b8155103e20cc01d87610112051c4c78e151b06354c1518e11060a19bc6ca82810632002416f41e1931e07842f48da31c2a1e9c3d7878b078a0efc23785630ee23842237c09f1b461e9c3d7878b07820efc49041e18f4e263c3d7878b0ee621ec3b080f70bd20f141df87df0aee078462b809f0b7e2c2a0f0c77301ee15dc23d846f077e0f142f4876110f61e9c4c787af0f160f0c2d785b50b5a1c9c094896115ae2b3c57681e1162515de3b980f70ec214242bb47df9402158c2d7c5af0b661b823b9c03d07f6073c3d98525280517a63db87a70d921d8405c898f26da03dc43d86211796207c411883311961dcc3ef859d0bd11f7e05c86ad18f2270ca568e111ad63fcc03d87df1aa9270e63c8de51bb635847f9806900f6353c1518b6a8ee734eca50819b053117a6044887b01ee2f2c41188cb104a230c4c78621028e02e435685e91c46361ca6089630aee1dcc2318da51bca066c69d45e9a95a11ec2f492af1bd252846ab49ad8612) (ReplayFast.packedGroup 6 0x35ac07b806f1a2218943b08147197600d410288231196209c43c87f5103e21f4088838507820f141df847f0ea604d46a28dcd1ac22354354821300da024430e866d089a112c3df81d906d6036c47686ff178904d63128035040a209c43c875308fe208c46587f5103e20cc3f985e7026901be0a38fd505fe03dc1e183c5077e0c1411e82a9138e01bc23f82ac80df31e40378cbc855331e41058305047d08f6182830b05fe31e41e1823d1a5e344c68a83190e7e2eba11ec30506161d8417f80f718f20554370882510aa15a42878567081d087610e8c7904160c1413783451b2d087663c80f71ad234a40aa881f01d634042fe803501120eb41d7821d1c3e264c6a4421d98f235a4694823d18ce082c1e183bf0df60c041838d8504de365c079831905c208741718ab5164e2cac15486dd02fe0f2c97745fd8bf63352156cc79055a361a2fdc1470099045607981148bcf076423f92af16da517409a8c150b7a1efc5fa880d179d15ee7118d491a0d13a62748f268ad7129ca99452d9e4e10fc92744e9a29603347ce441582fe3c9a1ffc4e913810ff605c866701090ef623692b2876330bc75b43ab81ea0ec2158c031005600e471942a58a2203da141c2f50d9e179a139c7af1f5e00ac739424f8d2a0ac2116c3c30e6a0ff20cfc43f1c9105de489878c801b01cc240800d02ee0fa49114177800e01cc23c800d0902017c1f4923e801b01cc23c8481000e093c1168177033e017c91f936f0a5624f484d923d0dae13e495a881f104a22444618901001a476a0cfc007090211e4127822d02ee488c9b7852b127a423c91084f9256a1b5c2409223103e209444888c312024734006c19f05fe003405592c512c508b623c8007045a3c6c02f8f04845b08b424080070a260534141805f244648842c1851d04e6423a141c4790902001c91f923d0b06147484d82738dee18dc079800c849f491402f9228845b141c07a8479000e053431b909b00be423a0bbd01700be401a039cf4d000e05dc7ca84751f3601cc7cc81d5927a14741ff801100260eaa039c1d51e7613ec71e803700e608b45cc407381ea209c401807283ab05dc7ca847528fe3e6a0bdc61f292222620bbc00700be019e7c284291c79001e141846508da01147be80070c6a187c336806728fe3cea033c06707d23e8a033c8b9042e207c4138f9910fa200c28e8e3d120a00240798f630dee15d42278483085217ec7c24045808a009c31a828308ca019c01e900103aa485c12791c90c3e4ac441188cb0cda53d43b888251186209c4018ef70a260534001814502ee24042f5817b0daa1b4c39c8ef71b7a36e430f91210e461abc27f80cb25ad093e02280270c6a187c141846500ce00f480092b1104e200c0ea92171dee36f46dc8469070a0a54890872321ce1ffc1528513120a0534001814501e213fc0ec857a83ab0a0c23280670e460a0c2328635000e019c022803d08be48040098027049e400477b861f2562209c401866d04e607540a6811502e617543b289110d5a1352139c81f10fa002407a92090a3e1adc2ba844f09061332127c09d008907562798073829a1f92022c28308ca019c039921708be480407b800703aa0114800852d01fa04b2022c1d50c6a187c141846500ce3bdc01692b11046232c41387ed103e01cc90b845f2402001c022861f1dee00b495888231196209c401881f10fa05343f280f52412147c12780c50e4613fa022c87d050611940338ef708be480407b80070c6a187c279814d09f6482412780c501be03744fe8723020e431c8fa81fb008a2462127c0a300d2093a0eac6350c3e0a0c23280671dee00b49588007033a400477b8827100634d40b983b480e70a0c23280670c6a01cc8008ef70a2607540b99313104e200c1da41d58506119431a806700e640042898ef70c3e22e4413880303aa0314391814d09fd0756141846500ce01cc8008635000e117c900851320023bdc20a88b9103e20cc051806900f6439c2fe83650ffe01dc03c88231196209c401887d0df603dc30f866d0a6e05340a28905000603c4079916328d609cc0e981d5077a113c2ba85d1075e0a621dec483077a134c42e86ad0f761a12139cef7065a0cd409f890704e62d3a20ac8b9103e028c0348823119621f430f824f8cda17542e787650aea1a1422786ad0ee501ce141846508be019c90080070c6a03dc0ce80fd291614842798ef7085247bc01692090dae187c33691210e46081440f88251066230c48091c9052a439c20880730502427415190c680cf001c31a861f00ce519ca3f93b10b6a147492694671e5a053427d824e86db095ca2d424f81ea516ca338af680cf019c003824f06da10543938f20882b10a49d8851d24410ed60a6800286db034c31a424f80ce18d401f80070c3e4a549d885f50a3a093c0ba8415008a005c02a80590e9a37f479090cd1b3a053412080a3018a216a127c0072762147494a85f900ce00fca3386350c3e0a0c94e80d31bfa3c840a6824f018a1f7493a89fd2199093e0a685131172207c41388331006241400180ed01e605cc8c480a305ee01ec1b2932b21d9034e30f874c80cf18d430f800728fe034c94a93b10bf213cc28e901f1cb6093c29e929d00ce1b5c40f88251122230ca2984dd12023f6c0768ff5072e0bda127ce5b252a17d4680803f28ce))) (q (q (ReplayFast.packedGroup 6 0x1d762ed85d70b8e17143ef4449899a1d74204892d08620fdc6214409a60210246ff8449192d1fb62138e0c8fbf312457f8681011a311405c89fa8f6b1ed460847dd8bba175c4a484e318591ee61ee8d1b005234d43db8dad24761ee46d984811b6e02244af829a8f7300cc0bd95048f6f00a4236923a8f6b17642ed85d7182e138c60d47ab8bba112c3b688888b8711b423f8dac889310ac6e4406d8a160f72014cca70f56370c036802908523742036c3dd0a26142c684947f1c2500a63d58dc300be379c653806d0f56370c1ee85dd0bb210fc70d86290052112444288471152541470187af0b863422014c43f1c3618a401483dd0bb211ac1fc81ad1c26342428e814d0756380a2e1c5c32a32384a3d7c5252a451eae21a8ca68f4f12042e045c38bb2175c23585c2876b05fc1da479d829a16ba3c6c4f91b65085e31182168ee720a4455476991ba2ce41618b7887bb389469883dd1b8e10d4656444788ca111a26dc25304090f76656802d0c3e1da4670936d1c42096c96183dd26da38842ee85d90bb621f4448842b1ba6017c6f593b10cda111c22784f308d2002470b84db0a3a381a3b4ccad0ed210a46e94769995a0f7402f8deb06f235ba36dc05704521b6a3b3c76f0a16258a3b0ced71d9e11e4717475ba0d63d0c23c90708e9b12bc1884745a9620a6a117c22f0e891d26305923a8e8b1d1421484271ded1d1668e91ee8e73129c366472987420c52386c7150e1e24e2382cc4115251c0e5c48573148111563df8b30856f02d4111835f08aa41ec15b464da77a19340bb4179a37646dc7b891af02f23fb237fc43f2055105672e84151c7d0ff61388d2304ed013602683fc81fb013407e4547809a151a37bc04d20dd0aee02682ba8103013404046f1809a1f72373c04d0e89166602685988863013421846e5809a2492059c04d01651b7e0268704810b013404246dd809a42da36dc04d23a11b5602690ac831b01340c646d3809a40a235bc04d1b391abe026903c8d5301345e64673809a19ca0c8c04d032119d60268674874f01341d34663809a35c232cc04d20fd18de0268f928c6b0134740461d809a421a2fec04d1ed517ee0268b088bcf013437345e3809a25e22f0c04d0bc1058e02681628bbf013455f45bd809a2a222bdc04d14a1157e0268a148a7301342f14517809a177a27ac04d13e112be02686f0820f013408344ab809a25f2226c04d0f71074e02681d28833505c2719366881f01340c5920b03261782096c277009a189c03d917f0a720f3c05c823f0c720a5429f803d1eb604b40b382b303e21c121e5c1c1221e442482584192225070e2db81dd176a4bcc0e143c58022502a1e1c1950cc622fa074c4af095502de05b80e88783004400f837a814b004405243bf8c32430a0a9c39702a50e6638787150c1d054e05a8a8702a50e06136837f9eb652e2052c01f01490dee93186f486d716dc4bb4345872e451a1a0c397053e122c8a3860f0e220bbc1cc831da73a0c4a17acb4505590b8605c87d1055a40dc1d78dd5298a1ea473f848b0ed20a9c6328ff3061a09b419b82f6855b01343e892570d910aa623d94928423122410842a5a38e396a0bec17d12b21d220cfc19f1f990a0e28785110bd109ee28b922f08c6490211ec23d0852106c76d423da38210d476e421d8d3e508418e41e1906620ac12441678ef2183c149875b02cd072611f859e8383393c0e081c91fea07463149295053d072621f8e4e838310d47f74153850a4a1c15b82250f562a940a98380830b4e440c288f50222215c90e8310834b0a141bd81c70dc9055602290a6828f013401f8f5e82872c048f88d2322b504d630f8619229d03de3ef84d481b72094461865881b34d3c001406fa87e050c50e404d81b6013463c820b07820f14138936d0536373406d8c79041609b4026827126da04d41df83c500de0a7c5e88305060e0364a73814681b3496406c84f30ae603dc63a414780de0f141df94d0826b036c0268c79041607440e082710c521b6a06dc0db00de31e410583bf03a20a0c1e2859f06fe1d8451e804d07821edc3d386c9053632dc6e680f718d6323c2368ca481ef01bc0a68ce3195e341c1bc8cf681b70f141df806f009a0f040e881c101723f5436d8a49028e025c2fb82930ec201bc63c83c5290a15cc1a28b23054630a206cc06f009a0f141df80db01b2167c9d88fd481b3036463c820b04e1036e6f880d9a6020132037c0db1ada01bc67494db1ab601341e081c103920efc1838d5d01b231f40a68407053e519c8fb40db9a2201bc67486230ec2317c413821710063594a368d5901e6241463e406f81b601bc6b640dba9b626b2037cd11028e01bc6b48cbb29b6356c17d8d59009a1b6439d896d0a1651fc6b3406f996e013649a804d053e02242fd404d843a01bc06d8135009a02247ea83c5077e07841e2804d01123f541df82f50d5a0f141e0804d01120a6c6e68fd5004203dc01a81c9047619741d78155047a13cc0d28af30abd08f637089d11a59069663c88430af625d467b851b1bd1055602680f718f20f141df81a50682349c0aa86250dc2208c27988cb09ea51d411e857b0b7a4acc6ed423d98f2055495f857a826b01bc026808901ee0f041e2895304f5036e03780db009a03dc0448a5281b701bc67480f71a220a94a49406f80de) (ReplayFast.packedGroup 6 0xa64081858922620a242bb43dd8cb6189c23e847707da129c362857b0c050eae8aa9052865f33bca744303967a0b345e3424784a6091c7d342e5865e0cdc13642e388d6120478942bf9da610a48d44029805220520dcc02903710a4601487e683631e0c3bf844c831b38d41364125824a43948264125807600dc7e240fb81f645047fe914a81f703ec88d8475223d03ee23889cc81f30c541878941024a063425782bd250e015c111829081cf0afc48791a281771adca4a406d8c4e15ec3074055829603d4280945a806b3f5c8ee402980520fd4036402981f203ec05d8ca10c7e00a4313857900aa01b42888039006a197c33280b90476329c37080e70966324426f8b9f096103ee219806c81f306c464580bb886a01b60d88035005201b43898da880db0f7464383dd1a3610fc6de8055029a18fc01486270056198422386650d5a1b143618dc3047624c42bd861f0c1e2fe4335881f104e2e1c488889110061d9438d84f3000653fc2df8db30a3e36da02ac03500520154036871319e501b602a803500da026401a807b00fa00f401493ad01f214bc181830b1b6636b46a68d7705ca367a036c0290176410c0148035007a03e46d98303061235dc0368d9081f3149c5c6406d8cc201b401a803d01f61b8c07c8899109a0b8c18c80fd251234e205dc06d006a02c60cd8779081d01b60d8806d005101561fc83ab006a00a4293803d00aa10040c98b8c80ab00d401485270dd613b4058802102062e9401e81b100ee02ec01287dd00aa14247df8dca880300d401485270dd613b4058803d080201e40c580a2880300d401485270dd613b40588021007a074c26c890e8163040c01e8b8d1692062c0c98095016204f40e943f9875610d421983f508960fe4200444b817206c40148ca11916111e313874e8813427454b9288880300ec0d88035194215e4645863f0802137c64880e7194d100600b8021273a016400c803d0316064c35743f989ee325a1fac43518ed06c620d81b107bb00a4315929500690eae21a8c728123147c2c285410e3e113201ac0350bae2fba01ac3ab099a0eac048803508ce11fc6f38489083637421d5c03501221db42424091988e0244014862b110e005400783f90a5226bc1d587a920c654b42cb8593038a114432343ab812200a43158887002a00441fc8529135e17642eb854d0a920714a95859708b2102c3ac40918122370a0dbc6270d8a13d43324091812213343304091806a024433084891b5206c62148c86812336b42e18d1b0bba112c43e88c9111220a43fb879b036206dc3ca861f1a82024426392b28223120491d406da08636a201ac029006a32c40369043198503e637180fb175500d6200803509e600a42918cd101ea53fc44c880518da00ac6a14035880251cc014c029022203e401a930119ae10fc6364035805203e466e8111006a0f7427983ab19a2147466984091996017c663842918d90eae01480f9075632c41ee85d907e90eae01480f919ba04441ee844719a21b5c1d584f30a56541466988910ede237c3808cb719ad0eaea3d811081f3044401f9501022200fc1fd811101f214741d5843f022203e428e83ab084e322c08880f90a3a00d41ee805f193632442048ca6875700d4088936d07ba386c70684091bc2017c6e78429194103e6264811126da0f742ec80f9087e340c6ff802b029a0eaa07ccc9707ba541444888df07ba1b5c264811126da328407c8c72899304449b683dd0992142c2e08e1b1a5613e4a82889910524c4a2e0c11126da132421f850b87ba1b5c0888ca1194e13e439d95051122237ca3f87a519351326088875d006a04449b683dd192e380c6ff842b1b92017ca3f947b1bb237ec2798408888f1d74088440988d22292088c4090222111c6434111822210d467984c91b860f742048db70ede186c28588e71052370c1ee93131a35142e38485eb0db21cfca8844c9881210d4a8b83dc896b11ec91d4447896648ea088c1110812175c179853b088e05346088c870967326c23d8ca6888f175c548440987ba17642ed85d7088e12cc2048cf30a26321c0a68a911542138c54c440989663efc20444b3888e0f743c68db32a0a370c6438d1b005a05ea258c4350836328464584890c7e32ac2f14447806a111c21a8c910836322c224c4890999111e21a8ca70883119491d4409805210060368cc287eb0e4c65a40e7888e21cc6f1406d886a31b201ac3dd00da00d4287866080db01b401484b107ba0fd433084090802541444c8829276214ac07388b909651026036802909620fd4393866087eb10d42bc406d87ba121425a806d006a198423d85c1115221dc58f84b2806b00a425892950c52132421f8578805300a41ee8485006a12d4259850b089100d601483dd090a12cc20486610a1e00d430d847f1eee0fd2204c4090802075422087ab0965102627c9505113220a495a84b2805300a4204876d88fe48ea224c7a70eda22aa204c3dd005234d43db87b9081211243ae87730f6a017c6e5842919351ed669a80290bae12043da47739a42377467c87a70ee622e23aec52528f511260ea851d2602378421f8c9088131ee43db8d3500520f742048dd92a0a22644498829114e1e9c6ee947f19f222e469044098f7200a42ed85d700be54b420484cd08a6112460b84810eba372c29a8cb70fd9)) (q (ReplayFast.packedGroup 6 0x129c05c807d04da0f9c266848d019e160c5b1895f0b7a1d1415d8c650e4a08b427840cf84da01f41d4844d017235e432e92950cb6008406782990c0615ec32c84af212203e456540cf81720f9c01081a1052a0aec4c285d10f0a173a004c29f05360154253865d0cb608ec05c8021298a52e42ea85d10aea033c07f8739099a120c25984f30cb2183c301866b13ea38145618ae3029e2eb43f7881f104a002407a887d10aa113c08b851f09de07e463741178a6e0c048ba40ff8172008432d865d00aa17443ac85d50f421b1460687250236180c020871107061be2067c0b90042196c32e94c500aa52e42e887590baa0a7c1cb92350536129c11d86ad24fe06b428e85290022004c013831101fe1b140918b8b0542045c3ad80cf2419045e1a3926f0e8615b402840ff889a0b941b840d9829a2eb202ac055260213cc93f8027002219740d6936d0cb608ec05c80210d5a03fc819853101b20d0c1358361022e047c563829b02fe1694096866b090211a47a383ed1f2105fe13584a70cba196c05c80210512430435f860f0dde5192096d36d053e0e1405c9301297204b42b68573270d05e65388a5d27f629aa0a4c96b0b5a0b1c4368a3f148a283c4318442825b135c05c8c471246138c77e8f7f1366282c4aa89fe823f0a6c08dc0210801045e14f83850172045c08d8fb31cf23d3c0a6817f019a52e44c3411b8402209c401811f1cba1054774811b05f203cc762411f8402209c401812d019a047c1da85b4825b3cf47b9814d175a0be47b2411f8c46080441388030852047c27f89fd1f79047e21d814d0ae6070479e9009203223ec17c846b00be45ea08bd253214613a479390270c461e7206cc1ad01720c541888385254e19ac08f812d0402209c401811701b2494c274928f1e4d0366100882510aa209c40180b90d5a036448841179da63fa47b7814d022d036606c85b51e523e7c0a58117869a045a06cc76b0e7e052471d8e59029e03620a4c73f02a24a3c1ad8051149612ec0668c18825b429473a906d07ea4a3a08fc0b90d5a047c0968201104e200c0a48481122225c42df800282930524001817f0b7e3dc4558873f1f4905260a78dec825b1ba409690ab1cf23d3ca469070825b12047a88f430ede1a9208fc0b90d5a17a41fc811f09020fb4798411f9e7a52347f640ff80aa4c04279927f004e19740d6936d0cb608ec29187110e2e0a7c183830104da02e4010860f246a52e414d86030512331484e811f01fe04b473a8429211904b610088270fea04b469f90271e720e3c806412d8402209c401814f02922eb48c3411f9c8a05e424082be80ab197432d823b0172008402a826b023e0c24183836105fa3fc445688db193e29b43fd8037259613cc4138803025a05cc0c5c341124104b6001811b029a064a08fc055023e29b445d853a823f015413584a71d160c1417d88ad091602e4010939d2416103c08f818b0252311c09e859880ab09ec253865d047602e4010823f008211dc096805511b6327c48f8a6d188e053c27985330532138c8328bad075a0c040d885a122c1015611f804108ee04b41ee84a70cb601f402a8ca30c1229b462382990832256c97d81690721015611f80410cba196c02a4477847e010474543ed8ede24421eec47707da0f7411f804103ea14ec258427b84f612ce020823e896311dc36284a70cba02e401085530962181c37944b187da197432d858084f73a2c11f812d04f60fce9968411064b133445f427b81720f7411f812d05320eb4a4a865b047209ec192952f23490c9632d865d047e015611d86ad03ea0152096c3dd00f6197432d80b900420a547f88db5025a14cc388830d0682180c08689370ff60284490427b87e20fcc21684a70cba196c11d80b900421ab446d8c9f123e09ec0a78bcb0d8a2eb4413806d100619f400187590d2e168c180918f064a45da1eec3dd05350ec63d186c30d3e0ec224ac0b900421ab43b287d100da19ac3424485805a2e82233c53d28b1115e03e85d108ae125435b44598142010a225c5c7264a54c40f8858b03a5111e32e865b017200843ac86970b9910c678f876f1e3910061a087f887f339740888e2687eb3d2c066905686e30dc40b143b18e721b349e3845c868b09ec2ac419381e60ec202acd7319ce181430f8055033600dc5fc814f104e200c11a81490a1a40e45d680031de63ae4953866b0326314a11acef508363c0a0cdce510836394a02ac61f086a0544214802d1fee47b4102850d00aa209c5d691eb1006456400192a70cd62e1c0c9c5bf122103fe91d823501fe16fc2d38a1b06aa2c1a07fc5ad06aa282c1638b9a80a7014c36d404194da03fc32e9471053e0a6c31c80b90042064c0cd86050f5e01046238d930861066e05c80210335064e05c80210326066e0ba94f30d3e066c17f88828337016c68683c1177d064e13c80b9288a1d0c4c6856f098a15b409494c5072e2994510885f156103fe62381930cba51c407f81bf03360d1403d82bb1eae220a1a2c0b92739066e0c980b9292903fe0c9803d0cba51c432d80b90042066c0e281c701fe01e437b9289004a25445af83450d51066e01e80b9004217ec0cd807700f6177c09f82ba833717ec4878ccd004a074c44181030abe03043234193807a1974a3880b90042066c0c9818b0bf6311c3c880990f9e) (ReplayFast.packedGroup 6 0x192427393570c52189c02086a100aa49d402d8411127604ac95182950085015602086a1188e29b432484e326ae18a4313864117ae51146739117117e1c2c10a873104a2094c36287a90c0a43441b19395065219a403685a10a4208d2020cc470466348ca22933e8013002491d402788264fb409e80ba80170a4443240098cba196c0048027001601040d68a5b105a015404086c5280a311c5a1829a8103009c00484cd074a118202ac02700121b0c34f8a5b08c20f1493f400b8cba196c05c802114da311c0408a6d001609ac01380090cba196c05c80550d8a047c230405594da002c02a927f0022311c1358343004e002432e80b900421b3425084cd280a0a6c14f827906e60e141d3828d298a48d4a5c8307124601bc1e6886d10ca215c045859d0b42138c298408b92964ddc50293b713c1002e536865d0cb602e40108c47001602063d889170d3e4ae2005cc4714da009c004865d0cb602e4010805524fe09b4007829b00161b14040860f051219e49408238810312bc2bd831080170a6c5f98c47194618242308603100e139420c8529001610ec5904055804e002432e865b14b620b436286590b01009e536865d252a009c1d98c470762196c05c8021013202843e791f90c1e015436684cd06820eb4094907300da0204186826b081a05846f78024810304a417e946b018614ca036c3130fb6058a02acc470cba4a5400487a10d8a249ca0b80fb08ae1172013cabb0cb6197494a80b900420d046238009004e3cdc321892109660c148b94027a22e1c5c4909173052a256c18391dd04d9002632e865b0172129c02a8009068609ac07f802700da0a6c14f838501021afca629235060e0e5c3fc859d0042175432185d11246147493f875901c6003c0e284130896128477e93870ae63e2a040c08b01020a84013829f070a0a6c13c806d001209ac02a859d094e197432d80b90042531491a835f072e1fe4305927f00220dcc149809109421b1422686750a96071411b859b054202fc16380cf0ae6282c4d989f90d3227fa067c2c7054216b44c3899b0d32265205fc88b0ae605e2048cca30661022e013829b00aa257c305851d260102060048361004e5314013829b00da00241358055094e197432d80b9004202042ea85d10eb2046c305849f038e267a040c02705361a3430593010012009c14d868d0c1601b405c829f070a09e4253865d0cb6008404081c52182038c1a180210682022c4c5857313a5022e045809117361d445b940918ae6052451d408b941e15cc566408180aa01b45dd85d080db52e4013c0ff00120154013809901421d140cb81a1031e197494a84a70172008403680190bc20dec45f86c50ec64f4ca59844d0c0e460435b80bf099901b605080990172008401287450342063c1d9865d252a196c1af806d01020bf417883e10a6e180c07a408196060c4a036c4a70cba196c860813902ce46943628674804f197494a80ff0012015432d823b0172525463280810916028c013835f06c2022c189806d0402207c4488091019e197402a865b0476080441188cb094e187c24a90bb103e224407f8117087604b427985670ad2179c881811c825b045c09692a5029a1fba096c18d08ce3f4a08bce511de63adc27d94530aba2eb2067c65d01fe0c4c32d823b0402208c46584a70c3e125414c800904d62fa405c8361004211c4232843525d63b7c0c585e6812303fc189800906be0154253823b019e3be48019165029a2eb46b984f32042516404888ce819f0154253865d0cb635cc83083f1086a51643628ec50a7a514c06787371e4501b60368dba81170a6417e83e11e6e14dc2ea406d80120d841af848b053203fc13584a70cb602e40108be90626223454e86c500da0a3433c867519ce2d0424881f10a8e05c453684a5124236bc83a408180120a5405c94950cba4a5407f8055060e0be41d7812d0146009c08b865d252a03fc02a84a70cb608ec45f8ce70d8a0634040817f01163ae2040c0b9004213cc59480810ba616f43ac833c831b066c21a84291fed05fe5d6817f029a3c2420d8efa825b197494a80b9292a129c32d812d08260c920bfc8fb0ae62eb2096c0b9292a197494a901d022f17542e8943128b103fe0048055017203fc7f9810f860a122a07fc8bb0011033e05c8021055a03fc226400980aa129c32e80cf12ba043c85d810f019e129c4ae8609001212cc32e929500aa196c08b812d062a0c4414a867d254d04b639286770e89043e06784a712ba0024259865d252a01540878537022f4aac2ea410f819e129c4ae8ca3001212cc02a865d0cb602e408781170baa068429f411780421c4430786030e8a174422892a9188d043e253895d0c124a5405c8021080a1c44307833d051209b407cd09d117d033e25380b900421b1407c857b05c2033a07cc4a70172008417086c50966129c3a680ce81eb111c20240cf80aa002407a80cf0d8a1974253865b0172008430780f9018700840c78197033a1d1405080990cf20a24226918104da1b7435b80c305ca043a07ac6c50cba129c32d80b9004216f430780f5031e06840cb819d0e8a19e4144844d031a1b7207ac4a70d8a033c07a80b90042196c32e85bd0c1e03e607c867d01ff1d642e840f98172525403d82950cf20a247f9844d04da063411c40f58172008417040cf8d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x501411a8312835b06c40d694710eae5014a5943cd89de47721e2d1bf06650efe30f91b087770c1c05943b9817239821dbc0731f410ed67198f5525b50ec672d80cd1e75061e2b285b9030d0e6e003924a83130d4c329881107a61e6424940cf8476033a08dc39705ce21ec0c4811b007a05ac6af85c8872316fc6bd838d27d50e3e7a9826104aa39e2048d0e1007a02421c1c74106650de601282250de90dc61b08728843b002410e436f8f8a2bba116c75f045906ae3e681aa86b700b426d434f80761212011c0230b290d3605c85ca868f007c4ab4341878e21c2123c2471f6d0cf654d82d314dd0cee059836286734cb42c8940486672f7c5ab4325986a342a18ec5b3292d0c3618a801112cd0bd626a800a85cb2a042b68a84830f27940c342e1894203a4a9284c285ab1a0422a42bf852a2b2a15dc71306250ae61509388855b124411742a596220d5450f42a39d5e10d488f4291a09a399421b9058851b06c42d2427b936e2cb41698b32802b47c41cb833a8023003c00a8011177e29b2121c00904ed08de686822e846707d4117422d851a0df20f7d275174e2952070c4bf01c107763d194ce81ef02dc26a80f7099a1f549ea91c3037e52541b0835d0d920bf414c81d1297a2fa468c40b783de077405b80b906c20074333857316ae2e4c32a8065058a3ac20f7c1dd016e02e470e41dd816e02e45538361016e509c05c866715022aa45178aab0d02195c62640b78ade509c0f783a106c2007414f809f016e50cc05c856d155a28845588a851466292c0ee86810caa1a5464140b7894202dc53d417d88f63aca06dc68d0cf61b4a063c0db18bd002e005913f087e3aaa025c14f28b5002e6138eab0016450c31584290465002e613822d1f92012c87f814f0e7e414c31180370a26358c7558245087e16bc002836d10a644fc413882501e203bc0f2936d1006230c7ac80030bd6031c0058bb68097012c87b82f922163aac1168fc920a6144c0a6843f227e4db40be8f588097414c1168fc901e6012c1168fc9120a3aaa116ceab045a10fc89f423580b602b2119c1f9224d08b665b8c26842b00ec43a41f98c7e062a0f5d26f1af90786009927f0c0a05d43ed8a6c83a3189c0c541cf8c4e0736320818a839738bc21a8f68837318a40c54045808a40aa017c03b005d00e601c803719b106de0f0881e836317fc2fb818a835b13d40c541a9808206a20d5c7c90f86316a0d4c1a90c52221c008936d031651c42ff863b035613442d241ab83a218a40c586c509ea02e4a38888700224db414d8373280a133a0d4c6292209066e003924e831f090c79790ab24aa454c87990d3005a063a0c9ce5d03023c9a0c7c04905460efa0c6c13724c1062e33280090cbd047e090811e82ff00fc9e4417982ea09b2020c0090081059e0ab81b910ba0dba0b0c3bb076e0ee45ce4141941a262451a8751145104f612a8332825725a420341118222059c7ef812b07d217a2095cfed1f563f0c0b38fdf1c9a04f49b6812b1e6504f67f68111027a3f940b38fdf1fd60504799872702c1059e21a8e4c8223059c7998fe902223fb20b3cfe902ce3f7c25a8fec82cf3fa40b38fe31fda05c6234923a82cf04f47f2805f1fc24db42138fea827b10b47ef813d02ce4db4799413d827a3faa0b3cfed02c711e491d413d894204f20b0c6fb1fda39342f4842b1fc23eaca7c8fab03e6017c7f1866d276213cc7f386d707ca00fc3098891103218cc7dc8cdf02ea14f426e80ed0811052605282b882833fac91d846d08fe11e47f18fdf1fca017c2138fe0827b10e47f2412d801206da095c37908523f8c7f0805f247611e47f24129971e0a92093c03d09564a22090ca4f06aa0d3a08fc929178904763be87810899046e1148338812b07ac0908779012a06ac09381a880534fcc014411780121b2a087ca170ae62bd207fd123112a446207ac769139e26fa071c0cd13f9033e0e78b1c817f033c05f80b90186199a067ccfb019e13343518cdf0c76511411c80170b49033e0fd80df019e17f42fd861d026e2462067ccdf0f6201e404e8926818702cc13640bf8172510205dc8bd0a1a3f12048c10f0145008605c8021122e25fa045c08b086a10cc795408ba42a10fc77c408196ba31fa033cdf700cd015621f8e2a809f013c0048a6d188e02e401086cb168a4e8c02a86010bf247e427281bd027a04fc2a48081091e0f0413b8bbf0e223a440a0929517a1015602780090d962d146238055039a1c1c2a74055809e00245a28a6d188e02e40108055010217d434e82f501161524a1a822f252a1474a5c85a10395022e004864b04e102060278009168a09c41fe806d988e511474a946480ab311c53680b90042013c0048b450b2a1a841bd80551271013e5368c4717ae010458e84250c921394273804f288a29542088981138601561fb8e0e809f34cca99836280832f5c05c8a6d188e0084a77804103be013ca2283630faa470c194848b07b606f40df86c10a9e017431386290f620b545df86e4809f2f5c02081df29de311c31f88590d7e19947a48627085a1ac402a804f06c648d40368329053101b605c8bd70082077c62394ef0c7e216435f86650c4e3d2421686b100aa013c1b191c300f60ca418e405594da311c05c82fb05f214ec29b829f0a86009c24886b707363152020ca6d188e) (ReplayFast.packedGroup 6 0x1d4182812e826f1b2c138948f02b504be521826f066501d6182830b05fe4db4327816903f204dc7678e851d7a3bfc7398e39063200cc0978075293104de0bc927d211604dc21490c8826f188c102882510aa04dc0a8842902ba45a20bcc73f026e3b3a0b4cf1f03f210a490f410393e62b542d48a468203094c005409b9e3a026c77040e3800a3c1c35880598c520732024c51d065e17aa002c00b000a3bc41e99080804f00446664005880200148d0826b037a22fc31f940527da0af420882850826016408090c51de20124150823b00160174923908106b6207c415821b062e2094461920524060fe452b946b22ba1d9c8ff810301c6009c7bc4103829a3fec29086d4820306f42008005234209ac45f94052a1d001645f834302f206f40e4932d050e126c45f84011de2002c1a1826d21020fdc1ad881f112218fc29e81d1240a001494480ed046a0404081915d23fa1b64270857502d108d61a1826d037a07249968287117e001494480ed0802420431f81d104763fec15382350fdd001645f84010c7e07441a1800900220a9c00241c9917e0d0ca79826c837b06f400583f9080222fc2028343039209b46868317210209441fb8ef106b6209442a830d06b218fc0e88df8861b10140a88ef0839329540e441bd874210141a183a3080e0c3418a920507ae06f41ec87a10c7236ac1fc800b24221cfc2a694170a421eb48ff4407880a0d0c1d083d7037a06ec1ec87a10c7236ac45f84010c7e0fe4005862724220a642a6913b217603a2202c401080a46841fc800b06c200249a24405917e29548838bd68803457c90043f987f208ec84080c500163bc420080b32406017430f920104e20d6c215882323d221044dd92788803039404b83f91de210040de93ab001609dc1368641080a05e494481d100b64684902858902a21cfc0288576880b3bc421491e888030fe49a393cb0a7210049a393cb0a723bc41fc80b300ba4804138842b29e647a2200ce6d04ed0fe600590811de2094c05c815b1a4a1ad21fbc61f24050fd605b8bc88187030c02e826c87a300241e7c3fd045d0c6e91d831b053e0a6c1838b2905e6257c399433182ae012a18dc31b053e0a6c183867714d90c6e91d8abd247627d456188a3086a03645e8831a85c3201c14d414382862da44ef81431785072e0e58f6d24da0a4e2248604846b0a0c90285131ff5069e1a792b0833305fc14f418b801607ac644418380ba04ee3139104826f10ec21491a681ef2abc2d48a4c812b187c903405d80ba189c0c5863f060e0a7c266936d117d017617e862728e20c1c04a9405053e017407b823480bb0bf4183848b0c4e51c4a0281b1012a0a6414988cd0316060c8bf8009053e4db4184805d19260d8c09b813f07a10256313947105fa062c31d863f060e0a645f48983092d0176313830706121de4a38805d0012470c1b18c93027604dc8ce819880bb0ecc1e78627031618ec31f863d28e206c4184830729724db41d982e106622a8c6d381a700ba025426a4331a1760cc20f2c1e503b626c21f6c0391f590f9691d85630b7e08721b3c36725f50e7e9388f1c854f3bc40a58ffa852f48ec76b82a703523b2423d84651da60a5c76642a79d9e3b5c3b0847508e23b4ca338ec8852f06a4313923b11d638bc03e83a9025a44120fdc68d02d7134c14b4167875e05ac2fc85f718021e1c0fd826b053e0a642458167296507ee00a878f053e0a642fb816b29660acc2458787180217e415381670d121a44189801101fa3fcc49d86370b8a1b520b3c72d2832059c00885c882d719041f2839f24d21e3c2fb8c011a3e07ec00a93bf053e135406f80dd013a3714472816b00b6260a1f2c757073e1e2200ac64103720104110826b002a088c4cb937f0bf20ebc3964015917e08841d7826b1a1a0a7c14c81b1002a52ca110c0410ccd059e1d792a281e3055c0b393190051012e0468390800b09cc1728c99000a0fc40258ecf048a3c7c39f8e5718be209c41288031186541c2f581730eca16fc78c86b925d5012e1728435000b46849028ffb1de21cfc00282570c46144c41388250b5e214c0258803118603c400185eb09821f0c1c68221154d0f8654f856f17a50f767d4825b1f990f6e58790ca85b7317416d41f98c5207e20e3c39f11e104260e381bb09560424189434580ca0b92197c4311e3101fe03f8087093d0b7e2b88bde817722f405d911e852f499407440ff81fe345a0d3c1a701d103fe28a80fe843b0b7c197887e8287499c5b882c713c503a61a2923a81830024060821d01d25334a22832881d3030410e81b100124cb4a10849b0f16021c42c81d1060a3afa060c0e90d3e06c4060800909160a6446b8c470526050c1b140e981d2002c91d81b1052e002414f936d153a4bac1e9c25317ad087617c800907420f4c10e916b06c508760048a5504390f4e1d0800922da0d8a11ac29f03ba235a0dfc3050123024414f41ad818213340d68299037e0a14004940528e21a4418941bf853e122c05c90e1273903060df9405053e002496493bf104212640608ca30e5606b435090c10172153411a858f0c6908d67ad891c837f328c35090c1299a51920d6c2fd0c4e1a84860800928e2132c36781bf27aa0d8a0c1c183099a0ecc14f80b9091605fc9ce829903621f440d686271a3e4a2c33b94b30d7a)) (q (ReplayFast.packedGroup 6 0x466406d401d802e02e4333871c802f004c1d7829f012e532c04e829901be03743bc8c4714da243c38b8b7503a602cc2e28c33061d004e00b801d053e025c04e829901be03743bc84cd0026030c05f826b0c82024425580e1024e0de400f4013802e007414f80b9099a0374a2480130de209dc18487d7050e1aac33189390e3233fa00fc05315b10076009801d003e2f7c1fa8f14803f00745ac801d2996007c1c687e0803f0f1c00e801317be532c25080b90ae228341b585b70686289c9bb8a49003e2774057401f8026532c00e83c7016d005e1c294cb0742078c05a80130942005c00e8397003e015c04240b783c612845ef857112c2283205ac01d002602d416f8a34816b007c1c28017002612841dd82770c9e161c05a8b9b15620adc3e381e0816b0eec13b864f003e532c1d081e3070a004c25080b90ae203dc15b834903c10216057808517ba15c453340af85be28a2042c08515be0dac2db811f26ee0adc34d40858ae2284c1b585b702424ddc15b82c91471007e1d0801313ae005c00f94cb0742078c1c280130942015e3a5831d12c2043a00fc3a1072e004c2b78a5c802f007400994cb0172056ca24801f00ae0e141cb81e3094202e400b82a504de258405c8a630ae22f6200bc4a1015e005a02bc01d0172056c3bc829f01ba037c04e80970532015c13b826d0c8202140a9811b1b8a020c0c1830e810b007405c815b00ae5124a65889f04da09dc320829f012e037c06e80850122049c11e4057803e007405c815b2892004ca6584a10686005c02b889f015f02dc77e4057803a02e40ad80b305fa017414c80132996054c46683fd15962c142e890b10036260a00fc013017200740ad9449003e29d200ec0132996128405c80af003a02d402b8c0714ea2ba45da88b310a203f40818bc3072e0a140d28c8d05ba0b9c10583211751040e42f93190385015e08180b5002602bc250805701fa3bf2081c0b5015e0074a6580b9113e33ec9cb40fd803a08ec05c893e80af02d400994cb0172015c05a80af003a532c00984a1002e02de2b88b14816b195405784cd280a02d400e823b0026532c25080fd02062f9405b85a1030e138c324410381fa02bc2669405041602d400980b9003a1a4ca6581e309421b1c2f288b3116a20bc46882690d76040c340834481fb02bc26686ab272e02d400980b9003a1a4ca6581e3010a128408386c70bca22d446886bb02061a0407e410786a207b45f840b58caa0b3c05a8103802602bc00e89d6816b0b3c05a94cb015e00740f18013094248ec363868119061e5c34792f5272e068a05ac56d002502be00994cb094202e41dc87cb015e0fd40f180b5059e0d045f2886b11a22c542b88189217a0dbc3b78a4c816b1f2c25081e30d8e179445a88d1020e02d41629218816b128405a81070ae22df434a84bd17cd02d6604836f16fd02be1dc8013299612841a18bc902061b1c25094cb00260ee41a18bc90206078c3e580850bca22d4468810723060d5c47c8c09058a02d43a38397015d041e51d836f14ed040e167835306a2440c44e937681fb2ef408780b505c902be34a84bd06ca1f2c25085e50c5e22bc126883d1136093c05782af036609e4479857d270a2f8205acbb51162231440585b7071625140e1874b02ae363c5fa93310cfe022408982b10695015e1a88b91143d007e2b88c04802f02e450f8aaf06d629d2009c3f500260ee4a6581e3094213ac1938017145e29cc55482cf0ca62b6c34082e4802f248ca6583b90026005c1678bd6802f13ac0f184a1002e07242f940178f2e1a3c34a857317264e5c9be8bd504f2370458640138772532c0f184a10172004c5558c03016a2e5462b8695050e316413b835503d1004e1dc8013016a532c57381e301722b245858695161a2874250835515161a0408740138772532c04280b5050e09dc9a5826d0c82005c11c818d00ae004c00f90730206037406f80fd068e145c08385330939040e13b864f2996078c25080b9053e0e140814057877202d4143801702f20e5c13682770c824d2c48c829b1b9a0e14a6581e3010a074402b8a110f7e1a042df882d030a218202bce052475005e13b8017051a09b4114874300b6015c13b94cb03c6022406f85fd039e02fc0d884cd069a1b4c96f910102de218416a923a839f09b40e78276850f0214059830700ba0bf414f829907fa0afc1a6801b16c902d605c87d7016a0adc3a181e101660c1c02e829904e20ad42bd89390e3229b20f0c26d044a09dc3208a8713b602fc0e88a6d050e2efc0f04287810a0dec48c8011008509be05c8c5b0ae22aba11acf2b1c7a3c444b98e76839b509c19d412388da3c3a05bca7f07c22b5425088ff0172078c2aa80b70b7e0e3419285b0820b04140c340b7894202e4340836b0b6102160e681a9016e08d4042947b0a4a048a11ac235039902de0e680b7067608d63898afa84370e3c62641cd835209dc38e41c98ca2195419941bd887e10a400691bc8273006409c86468217042c0b4c0071afd02460e8831480eb01d400280e317ae32dc138809128f614940de409182d2410c059809082d3410c0e4816882f31de448c829e80eb0014071807502f20c1482181c980b2290a0dec649169d05e6182816980b2057613b833282a31854a258d7480eb038c03a8004825f1acc0ad4075a086) (ReplayFast.packedGroup 6 0x30920b8c0771172207c075817100ea080c10b90b304823ab2101c03f271252f44c08cfc82e32c74067831706560b6a07ec187060a005c04e80fc8233091c7a4851b184903f661080fd1d663a94a498c27222e1194087c4491d5103f661080fb21b2069c4138803024a10d40a687231e92046405680f321e903ee72484351f89027602e946716c9005e1828295030e02745eb8017034603ec18380fd021e096c120817104063f3a0b8c0070352002c23a87e8821f4ebc75940fda1b2043c0b88eaf1d66392401b80fc82e34364016824102e23f3c07e8fca82e3436410180fd21b60f6c85a913302e24532101d15321ba086c89b90b902e30ae43ff40fda562207c43e80fd0ede16ac86f9481227103f695888231196339460a90d681f7416c82b817120a1005e00b80bb9cca02ae21a904c802f02ec05587231e920174056853b002e1a1a055c2a3017610d41548eb2813b48ec04e83070156068c07d936d03360ccc39d843f1e5103ee9b683da81570c1c04e923b060a0a540c3853b01560f6c74494bd0aa6080c58040ab8a760bcc55c80fd03b20d0c1cb83a10fd62cbc59b83311699027691d8bd70156017410d847b08d20a740d1809d000d02ae91d8bd7060a3a2c0d1936d0436001c234809d84c20954738401781fe03ec00b809d17ae086c26f8b66813b1464055809d1f523f2c1548fc48157449423d914c813b027482084df1a8d02765eb847b120e1c8c87a94bd062e02aa00ac0150139079600a81e4833300540cc42a5802a4f220a1c0150285062e00a818a851b0054a9a4287802a0f920fdc01503f506fe00a81be850724b41cc427b802a09ea0bfc01502fd050600a814084e7005440e426f925a467207ac01501e909a6496864c84af005425b4147802a051a127c01507fd05de4968176849b00541f3421d802a0872125c92d2425075e00a81d6845724b41154245802a158a11ec0150d05086600a88ee842b00545f14213925a418a104c0151a7507c600a8a3c83db00543e941e9925a0e9a0f0c92d23c907464969180839b005410c41c3802a35e20e0c015273906ce00a8d04835f005440441a5802a06ba0d1c0152a35067600a859e831b24b47c44189802a271a0c3c0152929061600a8c88830724b4a11417d925a10f20bdc01524b905e600a84c282df0054632416b925a243a051c0150145058e00a81f082a700544e44151802a2432012c92d004904f600a89b4826f00544d2412d802a26e2093c01513c5048600a89b6823f24b4307411b802a269a089c01513a9042600a89ca820f00544d14103802a280a080c01513f503f600a89bc81f300544f540f7802a26fa077c0151311039600a89d281c700544ce40e1802a266206fc0151341037600a89c481b7005450540c7802a26aa062c0151361030e00a8a08817f00544c840b9802a279a05bc01513d902d600a84d2816700540b540af8d3e54ca055c6d920be317204ad23704b63c4a042d0fd209a095c7524015a476005425c83b880273ba405780910c26021476d80131c6202ac75186b31cd61c8441188cb077a0252042c0af0109004e05780ab1dd248ec0098edb08ca007476f4013815602cc7728ee9015e024475186b31cd60954009817f28ce067477581c10a261cec01b813d0bde0542059cee9015e02ac0598edb247611a404ac0951dbd02ce25a8ee8815f02ac057829f26da3b6c2458ee9036239ac009923b08f611947728edf0752520c7f992df025a3b8c0e0857507263baa057c09b015702ac76d842d1dc102ae7748ee101564db49158ee08157058c718409f808233d204ec4c305e9026e00984d4812f13cc217409580be092a048c09501222a3c773805f1f1d02568f180072475024691591da810b0fbc61c407d899a015a023c04701de1f6203ac51d28d1015e02086ca80a7188c1df4049875e108c386401f85063bec2898e50802b004c07280130092004c00f8015087e426a00fc0150026040400a801300a6015c00f405380a6004c024d36d0091014e05c815b002a004c005809d018a014c009819480a70fbc94a83fb00ea014a02bc71326da1bc2029c61119e213cc3ce4049802a007e21a8004802b007c0098015000a038c03a93b1252a1c4c9b684f30c22395c1398e731e3e3c6c102873b018e209478b88c30091005691d80150026014c122805d1e0d014e0098e731796208c420839f002a0fbc05c80c5001600ec029813b291d014e1f7815b05b20fc413682a10e0a147c07c403b80ba065200ac01301ca004c78f809d013e143c04b8e7300763c74029800b24760da400a8f1700ae395c17f8ebd02f602aca2985750a7a0d9c22d817503622c7409b4057842e22e200ac013013e025c91d839f06d20fbc05c8fbf16c617dc0ca83c30d72005406140539e3a3c7c312803b1dc2026c10488251186140c78b805309e6146c5c68e5680a7189401d8209104a230c2818f171046232c1098f0b104e21e410a89010bd63c642f88b63012a06c4921404d842e2fe200fc01301c90076224822e802f3abc0be8ea48027004c4a78013075e005ca628012802f007400b94cb01ba037c00f86df0099007e04e8017002600740e68c0f284e1de404b86e702122e9c8cc878f003e1e1ca6580b90b8a18dc7a28a551305007e009801d0f1e005c14f942700fa037c3bc8299013a))) (q (q (ReplayFast.packedGroup 6 0xccc0568db5009502b605583330ae607c2055c0a9058202ac05b8573017d02ae05482c5006236d40d981ec8097012c10c40a9a53215b42b78a4a814f061c14f404b8ae208f2018c031014e02ac0ab80ad027a07641d083af163202a491d8a25009502ae01883a1075a02aa053c3a100620e5c05340ad874202b40188333058e28ac2b880f4815b00c419980f70ae203ba018c3a100620c0c03bc56d01e900c603b83af072e0eb41c2811b0212044c0a980e502a21f241a98d7b03b61d2c0ab886910da2194433882f116e203c42b88c5276e1eec07a85b70ae24f0419188c10ef61074942873b00623a3403580f3261a19bc37e9035041e099a03bc2c1058601dc07a8571016d02ae5598ab7058e04da054cb3f164a0b1c06e40a7965a2c5c1638120814b0a9414f409d802e05fa03cc07902b501ee1bf82a480f304dc1698ab680ef02fc1618a3a80eb01d41da84791df101d61da847325b5012621980070dc1011e083857301b501161598938805f1c5c2a983b3005100ae017834f07d900a600b8299008a061c38b87f10e1e1c5402e809f002e01ec0fe802b0efa1e0408e81e90e6a0a2433d80290b9e011c98d81bb110215041174047833a0052015c07b008a1c5c3f8805d013e005c023879f27a61d549de807b0ce61c5438781fd0e2e1fc404f802b03f6270c0248338808f0bf438787150612017498f81fb008e01d456589c300920d8a03ac179013603a2023cb1d04e21fe4a02819d01fe18341e540458e2e1fc417e870f0e2a017404f801702661d5c34588cd06fa071c11681c50496201c14182131a460634353811d016500ae04f811d04d205dc2058713016500a6245829911b209c200bc3ad052a005c014802b26da09c4896835f23b900ae0148b65060a00a400b8295030e0e14044805d04d6445c11d8621024a02ec102882710f2200c40f887d106618fc20984831842309c25084df0056446489190d51f8a44948578ea518a21ffc995867108d20aac2d787b3000500ae21a8eb31bc63aa2014c3af074200a2002c0b509460012014c0450052005c14a818700560024a27932d082e02d445f40458052005c1828295060e00ac004826b289e4cb40a48c1d016500ae1af8271005613341ba402ba65a08da014c3a126da00ac1468069034648ec00b823b060a0a541c2808900520a8499683c1014a1a3c1058223276213cc0228047000e055479590f1246e03643ff919305fa4952023c047009a18645fc881f106601d4422843f1e2501d621f8e9a809b10fc73c4047a4760d0c02388c7009a117c03a8281016a411203ac45f0c261acc41c883510661f8c41f88c905ae0b6434281e511d221b44478075015212a4215848680eb079457c844f02b2012a026c43f1ce1011e30986b3068600dc5fc892f103e208c0f2883310820b640238b6b087e3a5a023c61317f2207c01b86b307c6117c336891111d21f0c434886d10a2223c02384a901ae30dc5d881b52885011e01b81f30856011c0658487186e510c5d8404583460114026861300ee01d421f8e4680ef10fc72140758cde3604140404d9cba3ecc8088fc1197e081a01ccad315d2287c18f8b10805300ac10e923b002e0e140448343007216741d78245072e0d7c0a1818503c606240b082d502ae04c41c8802916f6029c07c4039805605ec0d18089075e48ec122828703361ef410e8385072e050c0f1873b12f500ae1468077002e0a549978009003615ac183809f051a01e40d1801700124e8c4cf85d1007e0c140c3802b27620e2429a854302c6051a015c28d203a01f200bc02b26da0ebc0158017060a017460e8c46805748ec03a8017060a00ac11781a3007e206c9d8929503fe147430880391cde10fc2138e53009a3c0201cc0071b7e3caa015d23b00ea095c182802b0072011480b805f003900e6182802b002e061c21f84331ca24ec401f83890a3a0272015c295005601d401c8016813b4a7419440398822295491d809d0c2e00e40408195011608142248007103e10fc219883310563a4c1248e82813b48ec0d1803f10364ec494a851d0c22027405581550e760cca055cbf9042e02ac21f839a81573a6478694dd1d0d02760c78007087e3a7473d8e8f036e2fe203ac02b002e0c1414a8b1d025219140b6822f04a6095401f881b1e5a2c7410d923b030e068c146800700ee098412a80cf062e0cac40b8e66805702745b28075013a04d40158017060a00fc40d93b10a3a067c5fc80ab1d6a085c75640ab887e454410b9144813b4db488b802b00ea0c1407d805d013a3acc7528eb51a9211c4232810f0015027602e84351842036417c90f480eb01d49b680ba80eb399421f905880570274015830720b900ae182809d1f520a540c3802b00ea0a341484075a0b22c7403b80cf062e0cac40b9046805702741828fa9052a40fc00b8187015a01d49b6802a80eb399403a80aa805741341ef86fb1cca0464818905b0c3619bc0fb8fa920aa1b5c0158839102608344229051029214dc381402ba09a3994015889710f214146f1853d189e0eac1089050815b193c82d866f0b3a0d0c1059389015a52f413282a1208e0c5c4188c5d10c6212c4248897106e2114140827f20a24e3403483eb2a6e160c82a409d802e0c1414a816f030e027407e828d048205c4724824704060f72120c73d0406) (ReplayFast.packedGroup 6 0x1040b4404f8012008c01888a30352014c12c8009009e39e2029c009004600c445181a91c02000c1c140318046000c11f849900f9008e020802300061c72011c02300ae122401880af000612b2026c12d00ca02fa018c0c1035200c4004829f060a010a018c00905c200c40018023072a114c0e88009053e0c14011805d018206a40d88009053e01340b282f30d0e0c6c23e404d891a1b4c0c883d502c500c600480c1053e06a436280230912017434f844d0536021c4038373075216348608551067d008e1d2800994da00240118031002e06b2018c009002e008c018800900ba4db40d882992966000c1ca86c50d86027c006853b06262bac1bb844d22ae02ec60e403180120304011c6cb004602bc03e4023801248ec011809f00060d8c117807d09221224026803122d6016c325817516aa33ac35b89648063000c5eb803107b50136011800300120d8c117809f002e30e403e849105f60cb417e82e712421adc74540318b3a327c018804d08c60252026c1e704b64852018c00708f611a47774023800601340048363007e0f2400b802321c20c4c17388870bee00c404c8981296d01360118009002e4f5a018d1c302be438404f800306c60ba48da80cb10dd008e04e8009808200245368b6500062d1411f8021045e213c93a817500b6104499d93bb1106008c09f826f006100265368003007e002401086a10082213c54b8b45009a008c0c181ef1dd9013656a81cd059a2d3a004d36d084a4db401f800306660f245cb400394da000c0048243001b438401e8305054900260018009168a003401f88a104e2005c2458c470306008c944404ba36624e41788711062500360048b65001208bc08b800300fa48ec004848909220034050809900961adc2e380e707f9012e0b984f311b608ec30b8271193e352c944400d80fa045c24884890006090c00b923b0012129c2b5809f001a1fec0259395135215bc095404b80120ff2006c0092746027c08b807d091209c40ba8b450ba24e9427195128007000c025807c8007090c02681170012003405e805f00e22d149d180032972014c02ac5d112ca07144cf4053a47610fc072404f9c5211b4738404d801a013c14f8009075a014c6d082a1000608ec356923b009a1c84411884100de023416c40538006003408b84a1009e0a7c004830724d60eb41c28343054208ec356923b00ce39bc0ff84810f823bf439d8214809f0024896400d801a013c02a8eb2809f014c027800d04761ab402a8ea908da307c7324055887e000a029c00d00aa000a027c3d1022e0024006805f2259012e004822f022e000c244804b247500361e8804f000610fc0048b45022e129c536807d247609c4006805f213a1474070400d853601fc4a1806c800748ec02980090d9612845a2800304860d0c11d800700be00342ce947f07d20754896806b034601cc0cc8385053632a4a9981ff0a92023c066808d076239dc05a8f20811f023c081855b0201023e77e80ab016d01ae00480530006001c006824300d60a7c14c8c23276101ae00b94b8801b002436580530006001c02f86ad048608ec006817301de024400b807309023c9485890a124fa033430f8205104e208c3fa8841011e0b6403582a121de0e746e640ef80121b2c029805f168a38641c28aa328c9003600480530006001c0d18073001a12040774053a476002400180070d9608cc1384003a4760024795800301160024214805700be489a001c0091e56090c045805300061bfca3f80dd002e43840bf405387d21c4c06e4003829a0024853824304764954029851318be16bc4138803000605cc046809d1f4103be2148f2481d30a8414040339dae39a40778ecf01d23b240d4842501d23b240198e2f007e0f2407d8ed51db21cec0ae403381f63b5430f80ef1d9e00cc6a0881f104e208c43e87f5119603d407b40fb81de3b3c07481a91d9103d60748ec901de03d476740f78c623b3207ac05f084e3b2a077d23b01d23b2476b84a108ea117c3b08ed31d9a519c0ea81a303863b64768817303420444009877105d639a2074ced701d23b4c73482a901d2142476940e981d203bc0e184411d9903a61f780e881df0fbc08880ef1cd23b2407a8ed91a9211942388ecd1d9e07d430240f59d92035c91d846508e23b3400e8ece81df39a407780d71db23b240888d4908ca11c476682931d9d03be11f8ed51d422c7413a812e81d33dec91d40e581c238ec71b84691c7d038617181230a59037600383b7033611ac91b40b3872e02ca06dc0a10e5d02d628380b481af017414b40cf8c4e059a065c62b2a19006e00d802081730cf407040b58c46496a056c14b06d902ae2ab80b880ef1a0453a404b887e228a018c1631866074a013c48b004d008602580ab016a02b4018802100ed02ce6d888e1023d008614f848b05322d143ea9533151a1a740ee946305fa0bb4177862d0041012e06581ed015202cc065804b03d9032e065803109160a7c0e080ab00ba027c06580ad0c8501de03b80a906660c0c16080b6819702ac0188667053202ee8e194b921c201740d88421296502b60568031053e02d48e1817e816b07b4054804b01670b1416181b2815b00c414f936d015600c414f819d05324e8c0bf8363266a3e1ca5940ab815202ac161833300620b2c0ad8db50ae61512055c0310156)) (q (ReplayFast.packedGroup 6 0x6406690f51842036200ccf811aa23d82001c00106363f12000c001001a22ec000c00b0476003c00c80011e563b1472e86191aea209446180030042519c18380131e4e064c01140038476002c00c80011e5635d441288c3053e0c1c01040018032002c138800f0c3e000472d8003002e00940488047008a3c92001c23b129a209446188271006207c075829f001638f40078ec301e63ac464e861f070a0c1c796876701a6144c36c8c631e4a3c840a2870915a2075420181d7046a032407840018476187c00c800b04e2003c0008017062600940098047008a3b0472c817f0fe205cc04b40018476253441288c3104e200c00c800b04e2082c1af83610686003c14f8385060e007c02586b32972531414d8397000609e4029808d0bda1cec00085e901e60192025c00f1c923a7c69e8eb4808f011c14c4019801e006400b82ba808f0c4c315803f03464d8415f8da70095006611d802d0402209c401800b001e006414f8307087e464c8158d5124a9006614f800b04760c1c21f8047001e3f3487c801922a1011e91d800b06c20d0c1db80cd2972531414d8397008e09e43408052808b08ec4a688231196003c3ba92931caa3aec013c18100450096a3395090625008e286842e8043003c7978f2b1cba34f4762401f801e39047138d3d1c59006628980d8801f003c005801f0e3a007c007800b05f60bf400c8bd70e7a0054010825304aa04a44b488b928d6085c790401f803e003c0058d98803f007c0138025001e007c026800b002a00840388969008a10940358dd701260e1c0114045801e007c005801906c5009e17e8030804b007c007800b05f21c7200fc00f004e4ec4007800b04e209dc1958025004e007c14c82fd002a00fc17d8535021a46cc039401f8532122c01f8199049a065c00f857f11b1009e14f8025801e002c222401f85da0092007c01f001e08ec110401f803e003c013823b163a4bf41174027847610940ef864100d6122c14f807d03820c52007cbd7004e0bf4007804504d60d7c17d896928d614dca35800f280a01e417b81390aa5009e022800f003e09b411380270dda189c41d811e804f007c18a801f001e09b41128026808b2f5c007896904ee0bec17e800f18f651ac5948617034e2094461862d04e2007c14c80450da230e44a389010115003e007802104422d9200cc32b1f2d003e007836100e60052007c00f003e0064035c03117ae0c541bf81de8033003c1c08277003e0c54313826d0c82003c22c806b0032020c14c406b866e0cd40be822b01320a3a007c00f003e029c013400f801e007c0188314801f073c13b826d0c8201ac11c800f003e0292035c01f062a09b41148026803308e4059801927e1007e17f8301003d00c65eb8425043e01f200fc01f002e007c0358385052a0e841d783ad006208ec02f81df0c8a445a018c08917ae48ec0b78077016e12ec03a84cd265a02a403780090062023c60c407584da09dc03a809e80ef2fcc03b84cd265a01ca03bd06108e207aa035c06100560804412885500d601dc00f829507420fcc0374077a60e00cc0a78e5080eb088c03c88f6803f0be400f4067816a01c2030c08500bf094c1288032803f007c0338043886a018200fc0670c42010c015820517ae209c412826d10062154035923b0396007c98380b7019a473c91a829b1e6a144c03780ad01da46ca00fce331ca2007c02f406b97ae09b45f990fd1f8a02bc89288e306b2445c88e83170799019e11d8221084901860158621040a209c43c801f0dc2228c03084491ae61d4c58d406180ea4b6a02fc14f09fa02da02cc23b009a094416682cf29720a7c1cb94c500a5015e1a194c52972014a02aca7714422ac42dd8a6480a7015c033805513b2017a028c05d0141002e314807f0c5201ac0dc807700b2002c3278073280a43046f981cd010e01442ae806117ee30c43fe8052810f15cc2ad809480ef32dc03b805d06e2088203bc62900fd002e0d4800a80cb159c2b987e480c7018c03280b680db0a14036404d80ee30fc031804c80ef088403b80871d6102de071856d01bd00961458024816b195c01c40af8e7e4492055d32d0999002e00587930016309c0fc841e8073072404e4003800600e2002c00300090286001813a813f000c0c5409d8006056a04dc003131d025600180b88127000c13d408f800606aa043c00304e501fe001910480fb000c97440798006024a03bc003167501ce001944e80e3000c0d7406f80060612036c003113d01ae00192d480cf000c093405f800603e202bc0030189015600180c280a7000c625404f8006026a020cb97084a057200ac003002900c6001807714f1008e011800300622ba416680c480630b4416780c68047000c03c40099d6610fc8a78435224610ec0d4800a800748ec011800900061ab414d829f04f2010401888a3105a042c010824f00e20a141d68061028100c60278041001200c4001807d015e0d8c5e88776809f013c02093a3168a002414f923b0046000c03883ad00fa44b4a02817511fa015408294de809f01049d18b4500120a7c91d80230006008403883ad00fa1af4a02817500aa039421f80dc806348ec011804f0062002470281a9037a00ca027c003009e014c131838280a7013c01880230012000c35680530352001c1db914f04ba033412740538012) (q (ReplayFast.packedGroup 5 0x104000804900b605d4a7991dd005e003c0128023008a09e4027802b0052004c01f81a302d60fec0f086b7279e4b7a009c01300ad009e013843f003d0026188803d14da00b429b800928d500ee91d87f90075004e02180d501a2004a000c00102d901261508914808f0a840394045878202a2021c00119d901060008080807b0004374403b800227d201bc0bd015100c6a0280a8805f25a4054402d854201ba015c00119b500a624d80a8804f000482c4025856602a2011c28901510086000904c803f0004732401d8002412200dc00120b900660008e7680270004714400f8d5602a2004c2230151001e00086e906220b7402a400180022f5c003801b00160004007805f03be0184004801904fa004c232830f0622207c1d68833003a0a540c3820903824e2486b8b4700d203a200ec00908fe10d4715401b800e000401880070002003c187801b2476017c1d783a1013a0f1434081a480370104003c0150686003c0df801b04a6007400380d70625001e00a81bf2476003c1298255043604a476180070c3e00dc07992b1104e200c00e829f05320c4c00f822f290e065200fc17f187a1fc200ec015002e0e8414d827900b1006e0008bd68033190403e4013a92610d4982400d80c62f5a002c00b0007013c45f400180020014001800d04da00f403d400d853e000e0018001001e003414a826d006a22fc055800300020034136800f052a00d445f9117000a00f41d680a3099a006c80e400d872e0eb41d080050006000413680110536003415a82b306f6058c255400d801e37347ec8748800b000400783110002073a001c001001609da000c1bf001e000c0068ec50476001431280011cba03cc288945b011615cc02e89091e5d003621a8005800600041af83610476003c77c9165005a08044138803000a003400b900323960c4c02e802f04e208dc0a6811502e604aa002c003001200040df831a8007000c00688bb000700040018005003e0174010801304760fc400e8048802708ec2b086e0800b006400180010042007c02e83071dee004c01780231dea3a94359923b0532122c138800106c2001415683cf045e01b40ba80db02d61ada011c0010476000c00c801f1ca20c1c009800f1d6e187c0134019886a0062010c003000200ec00fc00f003d0066001800f0032017400fc0170625006600c8003047600040158b99104e200c30f8361001e053421f916301e60454482945b02e6485c183809109e6159c2a9802922050066000800f00320c4c02e843f2001006600b8003853e000411d830700860004001831b1d49000e183823b000200ac5cc88271006003c001814d016e) (ReplayFast.packedGroup 3 0x2000c11080048003000c00a822100ce00e4130825f163a00cc1ae92750001001600680188007003c0058005000e0044001829f091602c415240058012001400040098012001c325817500b6004417f8305072e220c01a823116c2497a004c46f000f003c028800f000e09ac004807900160dc41af80130006005c1898047005e00c401b946b02720bda009c021086a007a003c315001e09b404d80cf06e20eb41cb80068013003c028800f05360a7c0059235075a0e5c1d7800704d600ea003c00f001609b4004801d00361cfc003400f804e09dc138835f06c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30651 : (runProg 6 (evenMask 217) (s30651,get4 s30651 0) p30651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z7134,(R u1 Z3 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4898 u112 112),Z7751,(R (R Z885 u22 22) u26 26)⟩,⟨Z1765,(R (R Z5748 u112 112) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2531 113),(R Z6666 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R Z7250 u82 82),(R u65 Z233 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1944,(R Z5982 u68 68),Z1944,Z1944⟩,⟨Z2767,(R Z6768 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z7508 u88 88),(R u65 Z440 65)⟩,⟨(R u90 Z1321 90),(R Z5181 u124 124),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2143,Z6158,Z2143,Z2143⟩,⟨Z2986,(R Z6850 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z690,(R (R Z4714 u112 112) u124 124),Z7614,Z690⟩,⟨Z1497,(R Z5473 u102 102),Z1497,Z1497⟩,⟨Z2319,Z6426,Z2319,Z2319⟩,⟨Z3215,Z7000,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7161 u118 118),(R u65 Z29 65)⟩,⟨Z941,(R (R Z4919 u76 76) u124 124),Z7784,Z941⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5811 u102 102) u112 112),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2549 49),Z6707,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3739,(R Z7287 u82 82),(R u86 Z290 86)⟩,⟨Z1129,(R (R Z5047 u76 76) u112 112),Z1129,Z1129⟩,⟨Z2030,(R Z6019 u68 68),Z2030,Z2030⟩,⟨(R u127 Z2841 127),(R (R Z6794 u68 68) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z492,(R Z4062 u76 76),(R Z7528 u88 88),Z492⟩,⟨Z1362,Z5219,Z1362,Z1362⟩,⟨Z2169,(R Z6203 u82 82),Z2169,Z2169⟩,⟨(R u63 Z3023 63),(R Z6871 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z717,(R (R Z4749 u76 76) u124 124),Z7645,Z717⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5596 u124 124),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2351,Z6510,Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z7034 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R Z7189 u82 82),(R u65 Z70 65)⟩,⟨Z973,(R Z4959 u76 76),(R Z7828 u118 118),Z973⟩,⟨Z1871,(R Z5850 u124 124),Z1871,Z1871⟩,⟨(R u113 Z2624 113),(R Z6730 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3771,Z7343,(R u79 Z346 79)⟩,⟨Z1187,Z5072,Z1187,Z1187⟩,⟨Z2046,Z6062,Z2046,Z2046⟩,⟨Z2885,(R Z6814 u68 68),Z2885,Z2885⟩⟩,⟨⟨(R Z562 u76 76),(R Z4238 u112 112),(R (R Z7550 u88 88) u118 118),(R Z562 u76 76)⟩,⟨Z1393,(R Z5278 u102 102),Z1393,Z1393⟩,⟨Z2229,(R Z6286 u118 118),Z2229,Z2229⟩,⟨(R u44 Z3091 44),(R (R Z6903 u82 82) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z745 79),Z4781,Z7688,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5659 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2369,(R Z6562 u118 118),Z2369,Z2369⟩,⟨(R u63 Z3267 63),(R Z7080 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3602,(R Z7218 u82 82),(R u36 Z159 36)⟩,⟨Z989,(R (R Z4998 u76 76) u112 112),Z989,Z989⟩,⟨Z1928,Z5895,Z1928,Z1928⟩,⟨(R Z2695 u124 124),(R (R Z6748 u68 68) u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3845,Z7413,(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1256 u26 26),(R Z5139 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2109,Z6099,Z2109,Z2109⟩,⟨(R u49 Z2930 49),(R Z6832 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z646 79),Z4502,Z7593,(R u79 Z646 79)⟩,⟨(R u90 Z1431 90),Z5432,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6370 u88 88),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3166 127),Z6961,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4845 u112 112),(R Z7728 u118 118),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6619,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,Z7109,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z7143 u118 118),(R u1 Z12 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4902,Z7756,(R (R Z889 u22 22) u26 26)⟩,⟨Z1791,(R Z5752 u124 124),Z1791,Z1791⟩,⟨(R u113 Z2537 113),Z6689,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z247,Z3670,(R Z7256 u82 82),Z247⟩,⟨(R u86 Z1053 86),(R (R Z5032 u76 76) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2004,(R Z5994 u68 68),Z2004,Z2004⟩,⟨(R Z2777 u22 22),(R Z6775 u68 68),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3978,(R Z7512 u88 88),(R u65 Z449 65)⟩,⟨(R u90 Z1330 90),Z5186,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2147 44),(R Z6163 u118 118),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2990 u26 26),(R Z6855 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z696,(R Z4734 u76 76),Z7620,Z696⟩,⟨Z1504,(R Z5492 u124 124),Z1504,Z1504⟩,⟨Z2329,Z6445,Z2329,Z2329⟩,⟨(R Z3225 u118 118),Z7009,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,Z7169,(R u1 Z36 1)⟩,⟨Z951,(R Z4925 u76 76),Z7795,Z951⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5815 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2570 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R Z7291 u82 82),(R u15 Z309 15)⟩,⟨Z1136,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1136,Z1136⟩,⟨Z2034,(R Z6025 u68 68),Z2034,Z2034⟩,⟨(R u127 Z2850 127),(R (R Z6798 u68 68) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4079 u76 76),(R Z7533 u88 88),(R u90 Z504 90)⟩,⟨Z1367,(R Z5245 u124 124),Z1367,Z1367⟩,⟨Z2179,(R Z6222 u82 82),Z2179,Z2179⟩,⟨(R u63 Z3036 63),(R Z6880 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z721,Z4756,Z7656,Z721⟩,⟨(R u86 Z1541 86),Z5605,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2357,Z6535,Z2357,Z2357⟩,⟨(R u127 Z3253 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,(R (R Z7203 u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z977,(R Z4963 u76 76),Z7837,Z977⟩,⟨Z1893,(R Z5859 u112 112),Z1893,Z1893⟩,⟨(R u113 Z2635 113),(R (R Z6734 u68 68) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z356,Z3810,Z7363,Z356⟩,⟨Z1191,(R Z5098 u112 112),Z1191,Z1191⟩,⟨Z2050,Z6070,Z2050,Z2050⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6819 u68 68),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z577,(R Z4334 u102 102),(R Z7561 u88 88),Z577⟩,⟨Z1401,(R (R Z5283 u102 102) u124 124),Z1401,Z1401⟩,⟨(R Z2236 u108 108),Z6302,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6910 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4801,Z7694,(R u79 Z749 79)⟩,⟨Z1617,(R (R Z5678 u102 102) u124 124),Z1617,Z1617⟩,⟨Z2384,Z6579,Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z7088 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z194,Z3616,(R Z7226 u82 82),Z194⟩,⟨Z995,(R (R Z5003 u76 76) u102 102),Z995,Z995⟩,⟨Z1932,Z5951,Z1932,Z1932⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6752 u68 68) u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3854,Z7465,(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1264 90),Z5145,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2116,(R Z6114 u88 88),Z2116,Z2116⟩,⟨(R u113 Z2943 113),(R (R Z6837 u68 68) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4547 u124 124),Z7598,(R u79 Z657 79)⟩,⟨Z1464,Z5443,Z1464,Z1464⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6390 u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3186,Z6972,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z768 15),(R Z4855 u112 112),Z7734,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5724 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2510 49),Z6626,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3345,Z7114,Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z7150 u118 118),(R u65 Z20 65)⟩,⟨Z926,(R Z4908 u76 76),(R Z7764 u118 118),Z926⟩,⟨(R Z1813 u100 100),(R (R Z5798 u102 102) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2541,(R Z6694 u118 118),Z2541,Z2541⟩⟩,⟨⟨(R Z270 u22 22),Z3697,(R Z7265 u82 82),(R Z270 u22 22)⟩,⟨Z1063,(R (R Z5038 u76 76) u112 112),Z1063,Z1063⟩,⟨Z2010,(R Z5999 u68 68),Z2010,Z2010⟩,⟨(R u63 Z2811 63),(R Z6781 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z459,Z4002,(R Z7519 u88 88),Z459⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5190 u124 124),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2151 44),(R (R Z6178 u82 82) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3001 90),(R Z6860 u68 68),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z707,(R Z4740 u76 76),Z7629,Z707⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5503 u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2341,Z6455,Z2341,Z2341⟩,⟨(R Z3229 u118 118),Z7015,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3514,(R (R Z7174 u82 82) u88 88),(R u1 Z40 1)⟩,⟨Z964,(R Z4934 u76 76),Z7805,Z964⟩,⟨(R u36 Z1831 36),(R Z5826 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2597 49),(R Z6720 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3759,(R Z7313 u88 88),(R u79 Z328 79)⟩,⟨Z1154,(R (R Z5056 u76 76) u124 124),Z1154,Z1154⟩,⟨Z2038,Z6031,Z2038,Z2038⟩,⟨Z2871,(R (R Z6803 u68 68) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z518 15),(R Z4110 u76 76),(R Z7539 u88 88),(R u15 Z518 15)⟩,⟨Z1375,(R Z5254 u112 112),Z1375,Z1375⟩,⟨(R Z2183 u108 108),(R Z6231 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6884 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4765,Z7670,(R u15 Z730 15)⟩,⟨(R u90 Z1545 90),Z5629,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2361,Z6546,Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R Z7050 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z113,Z3575,(R (R Z7207 u82 82) u88 88),Z113⟩,⟨Z981,(R Z4980 u76 76),Z7850,Z981⟩,⟨Z1911,(R Z5865 u112 112),Z1911,Z1911⟩,⟨(R u36 Z2664 36),(R Z6738 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z369,Z3823,(R Z7395 u118 118),Z369⟩,⟨Z1201,Z5120,Z1201,Z1201⟩,⟨(R (R Z2079 u100 100) u102 102),Z6079,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2912,(R Z6823 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u44 Z585 44),(R Z4362 u124 124),(R Z7565 u88 88),(R u44 Z585 44)⟩,⟨Z1411,(R Z5301 u124 124),Z1411,Z1411⟩,⟨Z2241,Z6326,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6916 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4810,Z7708,(R u79 Z754 79)⟩,⟨Z1630,Z5697,Z1630,Z1630⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6595 u118 118),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7094 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3620,(R (R Z7236 u82 82) u118 118),(R u1 Z211 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5007 u76 76),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1936,(R Z5958 u68 68),Z1936,Z1936⟩,⟨(R u49 Z2719 49),(R (R Z6756 u68 68) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3866,(R Z7486 u118 118),(R u1 Z411 1)⟩,⟨(R u90 Z1271 90),(R Z5160 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2135,Z6130,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R Z6841 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z669,(R Z4634 u112 112),Z7604,Z669⟩,⟨Z1478,Z5451,Z1478,Z1478⟩,⟨(R u44 Z2261 44),Z6402,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3195,(R Z6980 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4868 u102 102),(R Z7739 u118 118),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1723 36),Z5735,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2518 49),Z6643,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,Z7121,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7156 u118 118),(R u65 Z25 65)⟩,⟨Z937,(R Z4915 u76 76),(R Z7768 u118 118),Z937⟩,⟨(R u36 Z1819 36),(R (R Z5805 u102 102) u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2545 49),(R Z6702 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3706,(R Z7274 u82 82),(R u86 Z281 86)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5043 u76 76) u112 112),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2025,(R Z6014 u68 68),Z2025,Z2025⟩,⟨(R u63 Z2826 63),(R Z6787 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4038,(R Z7523 u88 88),(R Z483 u26 26)⟩,⟨Z1343,Z5211,Z1343,Z1343⟩,⟨Z2155,(R Z6194 u82 82),Z2155,Z2155⟩,⟨(R u90 Z3011 90),(R Z6865 u68 68),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z713,(R Z4745 u76 76),Z7640,Z713⟩,⟨(R u90 Z1532 90),Z5507,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2345,(R Z6486 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z7024,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R Z7184 u82 82),(R u1 Z44 1)⟩,⟨Z969,(R Z4954 u76 76),Z7816,Z969⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5841 u124 124),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2610 49),(R Z6724 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,(R (R Z7318 u88 88) u118 118),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z5066,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2042 36),Z6042,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2880,(R Z6809 u68 68),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z551 79),Z4130,(R Z7545 u88 88),(R u79 Z551 79)⟩,⟨Z1388,(R Z5264 u112 112),Z1388,Z1388⟩,⟨Z2187,Z6255,Z2187,Z2187⟩,⟨(R u44 Z3083 44),Z6897,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z741 15),Z4773,Z7682,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5648 u112 112) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2365,Z6557,Z2365,Z2365⟩,⟨(R u127 Z3263 127),Z7056,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R (R Z7212 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z985,(R (R Z4989 u76 76) u124 124),Z985,Z985⟩,⟨(R Z1920 u102 102),(R (R Z5871 u112 112) u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2669,(R Z6744 u68 68),Z2669,Z2669⟩⟩,⟨⟨Z377,Z3831,(R Z7404 u88 88),Z377⟩,⟨(R Z1205 u22 22),Z5131,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2104,Z6092,Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R Z6828 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4454 u112 112),Z7588,(R u15 Z622 15)⟩,⟨(R Z1418 u26 26),(R Z5309 u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u44 Z2249 44),(R Z6350 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3162 127),(R Z6952 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4834 u112 112),Z7714,(R u15 Z760 15)⟩,⟨(R Z1654 u88 88),(R Z5705 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6607,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z7100,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3639,(R Z7244 u82 82),(R u65 Z225 65)⟩,⟨Z1023,(R Z5011 u76 76),Z1023,Z1023⟩,⟨Z1940,(R Z5966 u68 68),Z1940,Z1940⟩,⟨(R u113 Z2744 113),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3875,(R Z7498 u88 88),(R u1 Z424 1)⟩,⟨(R u90 Z1315 90),Z5169,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2139 44),Z6139,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2961,(R (R Z6846 u68 68) u118 118),Z2961,Z2961⟩⟩,⟨⟨Z682,Z4682,Z7609,Z682⟩,⟨Z1493,(R Z5460 u112 112),Z1493,Z1493⟩,⟨Z2303,Z6412,Z2303,Z2303⟩,⟨Z3200,Z6994,Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4881 u124 124),(R Z7746 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5742,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2527 113),Z6658,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z7129,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,(R Z7135 u118 118),(R u1 Z5 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4899 u112 112) u124 124),(R Z7752 u118 118),(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z1773 36),(R Z5749 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2532 113),(R Z6667 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3661,(R Z7253 u82 82),(R u65 Z237 65)⟩,⟨(R Z1048 u22 22),(R (R Z5026 u76 76) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1977,(R Z5986 u68 68),Z1977,Z1977⟩,⟨Z2770,(R Z6769 u68 68),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R Z7509 u88 88),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),(R Z5183 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2144,Z6159,Z2144,Z2144⟩,⟨(R Z2987 u26 26),(R Z6852 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z693,(R (R Z4716 u112 112) u124 124),Z7615,Z693⟩,⟨Z1499,(R Z5478 u102 102),Z1499,Z1499⟩,⟨Z2326,Z6434,Z2326,Z2326⟩,⟨Z3216,Z7005,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,Z7162,(R u65 Z31 65)⟩,⟨Z948,(R Z4920 u76 76),Z7791,Z948⟩,⟨(R u36 Z1824 36),(R (R (R Z5812 u102 102) u112 112) u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2550 49),(R Z6710 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3741,(R (R Z7288 u82 82) u118 118),(R Z295 u102 102)⟩,⟨Z1130,(R (R Z5049 u76 76) u124 124),Z1130,Z1130⟩,⟨(R u36 Z2031 36),(R Z6020 u68 68),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2846 127),(R (R Z6795 u68 68) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4063 u76 76),(R (R Z7529 u88 88) u118 118),(R u90 Z495 90)⟩,⟨Z1363,(R Z5220 u124 124),Z1363,Z1363⟩,⟨Z2170,(R Z6207 u82 82),Z2170,Z2170⟩,⟨(R u63 Z3025 63),(R (R Z6872 u68 68) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z718,(R Z4750 u76 76),Z7648,Z718⟩,⟨(R u90 Z1538 90),(R Z5599 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2352,Z6518,Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z7035,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3548,(R Z7194 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z974,(R Z4960 u76 76),Z7829,Z974⟩,⟨Z1873,Z5851,Z1873,Z1873⟩,⟨(R u113 Z2632 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z349,Z3773,Z7346,Z349⟩,⟨Z1188,Z5091,Z1188,Z1188⟩,⟨(R u36 Z2047 36),Z6063,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2891,(R Z6815 u68 68),Z2891,Z2891⟩⟩,⟨⟨Z567,Z4322,(R Z7551 u88 88),Z567⟩,⟨Z1394,(R Z5279 u102 102),Z1394,Z1394⟩,⟨Z2230,Z6290,Z2230,Z2230⟩,⟨Z3093,(R Z6905 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z746 79),(R Z4782 u124 124),Z7689,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5660,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2370,(R Z6563 u118 118),Z2370,Z2370⟩,⟨(R u63 Z3268 63),(R Z7083 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3613,(R Z7219 u82 82),(R u36 Z160 36)⟩,⟨Z990,(R Z4999 u76 76),Z990,Z990⟩,⟨Z1929,Z5915,Z1929,Z1929⟩,⟨(R Z2696 u100 100),(R (R Z6749 u68 68) u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z401 u68 68),Z3847,Z7422,(R Z401 u68 68)⟩,⟨(R Z1259 u26 26),Z5141,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2110,(R Z6102 u82 82),Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R Z6833 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4538 u112 112),Z7594,(R u79 Z647 79)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5436,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u44 Z2254 44),(R Z6373 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3175,Z6968,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z765 15),Z4846,(R Z7730 u118 118),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5721 u102 102) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6620,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,Z7110,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,Z7144,(R u1 Z15 1)⟩,⟨Z917,(R Z4903 u124 124),(R Z7757 u118 118),Z917⟩,⟨Z1808,(R (R Z5792 u102 102) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2538 113),Z6690,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z256,Z3682,(R Z7258 u82 82),Z256⟩,⟨(R u86 Z1057 86),(R Z5033 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2006,(R Z5995 u68 68),Z2006,Z2006⟩,⟨(R Z2778 u22 22),(R Z6776 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z450 65),Z3982,(R Z7515 u88 88),(R u65 Z450 65)⟩,⟨(R u90 Z1333 90),(R Z5187 u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2148 44),Z6166,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2991 u26 26),(R Z6856 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z702,(R Z4736 u76 76),Z7622,Z702⟩,⟨Z1510,Z5493,Z1510,Z1510⟩,⟨Z2330,Z6446,Z2330,Z2330⟩,⟨Z3226,Z7012,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z7170 u118 118),(R u1 Z37 1)⟩,⟨Z952,(R Z4926 u76 76),Z7799,Z952⟩,⟨(R u36 Z1828 36),(R (R Z5816 u102 102) u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2575 113),(R (R Z6717 u68 68) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3749,(R (R Z7292 u82 82) u118 118),(R u15 Z314 15)⟩,⟨Z1141,(R (R Z5053 u76 76) u112 112),Z1141,Z1141⟩,⟨(R u36 Z2035 36),(R Z6026 u68 68),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2852 127),(R (R Z6799 u68 68) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4095 u76 76),(R Z7535 u88 88),(R u90 Z505 90)⟩,⟨Z1369,Z5246,Z1369,Z1369⟩,⟨Z2180,(R Z6223 u82 82),Z2180,Z2180⟩,⟨(R u63 Z3037 63),(R (R Z6881 u68 68) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z722,Z4757,Z7663,Z722⟩,⟨Z1542,(R Z5606 u124 124),Z1542,Z1542⟩,⟨Z2358,Z6538,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z7041 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R (R Z7204 u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z978,(R (R Z4964 u76 76) u124 124),(R Z7840 u118 118),Z978⟩,⟨Z1894,(R Z5860 u124 124),Z1894,Z1894⟩,⟨(R u113 Z2636 113),(R Z6735 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z359,Z3813,Z7380,Z359⟩,⟨Z1192,Z5099,Z1192,Z1192⟩,⟨Z2066,Z6071,Z2066,Z2066⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6820 u68 68),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z579,Z4350,(R (R Z7562 u88 88) u118 118),Z579⟩,⟨Z1402,Z5295,Z1402,Z1402⟩,⟨(R Z2237 u108 108),Z6310,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6913 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4802,(R Z7695 u118 118),(R u79 Z750 79)⟩,⟨Z1624,(R Z5691 u124 124),Z1624,Z1624⟩,⟨Z2393,Z6587,Z2393,Z2393⟩,⟨(R u63 Z3272 63),(R Z7091 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3617,(R Z7231 u82 82),(R u1 Z200 1)⟩,⟨Z1005,(R Z5004 u76 76),Z1005,Z1005⟩,⟨Z1933,(R Z5954 u68 68),Z1933,Z1933⟩,⟨Z2700,(R (R Z6753 u68 68) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3860,Z7470,(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1265 90),(R Z5146 u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2125,Z6118,Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R Z6838 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4593 u102 102),Z7599,(R u79 Z658 79)⟩,⟨Z1465,(R Z5445 u102 102),Z1465,Z1465⟩,⟨(R u44 Z2258 44),(R (R Z6394 u88 88) u118 118),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3188,Z6974,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z786 79),Z4856,Z7735,(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5728 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2511 49),Z6627,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,Z7115,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7151,(R u65 Z21 65)⟩,⟨Z934,(R Z4909 u76 76),Z7765,Z934⟩,⟨(R Z1814 u100 100),(R (R Z5800 u102 102) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2542 49),(R Z6695 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3701,(R Z7268 u82 82),(R Z272 u22 22)⟩,⟨Z1075,(R Z5039 u76 76),Z1075,Z1075⟩,⟨Z2015,(R Z6003 u68 68),Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R Z6783 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z472,Z4006,(R (R Z7520 u88 88) u118 118),Z472⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5191,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 Z2152 44),(R Z6182 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3008,(R (R Z6861 u68 68) u118 118),Z3008,Z3008⟩⟩,⟨⟨Z708,(R (R Z4742 u76 76) u102 102),(R Z7630 u118 118),Z708⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5504 u112 112) u124 124),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2342,Z6470,Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z7018,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R Z7176 u82 82),(R u1 Z41 1)⟩,⟨Z965,(R (R Z4935 u76 76) u124 124),Z7812,Z965⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5832 u112 112),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2598 49),(R Z6721 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3760,(R Z7314 u88 88),(R u79 Z331 79)⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨Z2039,(R Z6034 u82 82),Z2039,Z2039⟩,⟨Z2872,(R (R (R Z6804 u68 68) u88 88) u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4114 u76 76) u124 124),(R Z7542 u88 88),(R u15 Z530 15)⟩,⟨Z1376,Z5255,Z1376,Z1376⟩,⟨(R Z2184 u108 108),(R Z6238 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3062 127),Z6889,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4766 u124 124),(R Z7671 u118 118),(R u15 Z732 15)⟩,⟨(R u86 Z1546 86),(R Z5636 u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2362,Z6547,Z2362,Z2362⟩,⟨(R u127 Z3259 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R (R Z7208 u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z982,(R (R Z4982 u76 76) u102 102),(R Z7851 u118 118),Z982⟩,⟨Z1912,(R Z5868 u124 124),Z1912,Z1912⟩,⟨Z2665,(R Z6739 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z370,Z3826,(R Z7397 u118 118),Z370⟩,⟨Z1202,Z5124,Z1202,Z1202⟩,⟨(R (R Z2080 u102 102) u112 112),Z6087,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u49 Z2914 49),(R Z6825 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z618,(R Z4363 u124 124),(R (R Z7566 u88 88) u118 118),Z618⟩,⟨Z1412,Z5306,Z1412,Z1412⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6334,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3152 127),(R Z6947 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4811 u124 124),Z7709,(R u79 Z757 79)⟩,⟨Z1631,(R Z5702 u112 112),Z1631,Z1631⟩,⟨(R Z2399 u102 102),Z6599,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3294 127),Z7097,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3632,(R Z7238 u82 82),(R u1 Z213 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R (R Z5008 u76 76) u112 112),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1937,(R Z5959 u68 68),Z1937,Z1937⟩,⟨(R u113 Z2738 113),(R (R Z6757 u68 68) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R Z7488 u118 118),(R u1 Z414 1)⟩,⟨Z1277,(R (R Z5161 u102 102) u112 112),Z1277,Z1277⟩,⟨Z2136,Z6131,Z2136,Z2136⟩,⟨(R u113 Z2955 113),(R Z6842 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z671,Z4638,Z7605,Z671⟩,⟨Z1482,(R Z5452 u124 124),Z1482,Z1482⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6406,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3196,(R Z6990 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4872 u102 102) u112 112),Z7741,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1725 36),Z5737,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u49 Z2524 49),Z6644,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z7124,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7157,(R u65 Z26 65)⟩,⟨Z938,(R Z4916 u76 76),Z7778,Z938⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5807 u102 102) u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2546 49),(R Z6703 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z284,Z3733,(R Z7275 u82 82),Z284⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5044 u76 76),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2027,(R Z6015 u68 68),Z2027,Z2027⟩,⟨(R u127 Z2834 127),(R (R Z6791 u68 68) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4046,(R Z7524 u88 88),(R Z484 u26 26)⟩,⟨Z1344,(R Z5213 u102 102),Z1344,Z1344⟩,⟨Z2156,(R Z6195 u82 82),Z2156,Z2156⟩,⟨(R Z3012 u124 124),(R Z6866 u68 68),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z714,(R Z4746 u76 76),Z7642,Z714⟩,⟨(R u90 Z1533 90),(R Z5508 u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2347,Z6490,Z2347,Z2347⟩,⟨(R u63 Z3244 63),Z7031,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R Z7185 u82 82),(R u1 Z45 1)⟩,⟨Z970,(R Z4955 u76 76),(R Z7817 u118 118),Z970⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5847 u112 112),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2621 113),(R Z6727 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3764,(R Z7319 u88 88),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R Z5069 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2043 36),(R Z6046 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2882,(R Z6810 u68 68),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z555 79),Z4158,(R Z7546 u88 88),(R u79 Z555 79)⟩,⟨Z1389,Z5265,Z1389,Z1389⟩,⟨(R Z2188 u108 108),Z6270,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3085 44),Z6898,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4775 u102 102),(R Z7683 u118 118),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5652 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2366,Z6558,Z2366,Z2366⟩,⟨Z3264,Z7065,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u65 Z130 65)⟩,⟨Z986,(R Z4990 u76 76),Z986,Z986⟩,⟨(R Z1922 u102 102),(R Z5872 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2680,(R Z6745 u68 68),Z2680,Z2680⟩⟩,⟨⟨Z378,Z3832,(R Z7407 u88 88),Z378⟩,⟨(R Z1208 u22 22),(R Z5134 u112 112),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2105,(R Z6094 u118 118),Z2105,Z2105⟩,⟨(R u49 Z2926 49),(R Z6829 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z634 15),Z4458,Z7589,(R u15 Z634 15)⟩,⟨(R Z1420 u26 26),(R Z5310 u124 124),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6354 u88 88),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3163 127),(R Z6955 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4835,Z7715,(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),Z5706,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6614,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,Z7104,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3641,(R (R Z7246 u82 82) u118 118),(R u65 Z226 65)⟩,⟨Z1037,(R (R Z5021 u76 76) u102 102),Z1037,Z1037⟩,⟨Z1941,(R Z5968 u68 68),Z1941,Z1941⟩,⟨(R u113 Z2745 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R Z7500 u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),(R Z5174 u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2140 44),Z6142,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2965,(R Z6847 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z683,(R Z4686 u124 124),(R Z7610 u118 118),Z683⟩,⟨Z1494,Z5461,Z1494,Z1494⟩,⟨Z2304,Z6414,Z2304,Z2304⟩,⟨Z3201,Z6997,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4890 u112 112),Z7747,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5745 u124 124),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2528 113),Z6659,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7130,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,Z7136,(R u1 Z8 1)⟩,⟨(R Z887 u22 22),(R Z4900 u112 112),Z7753,(R Z887 u22 22)⟩,⟨(R u36 Z1774 36),(R Z5750 u124 124),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2533 113),Z6670,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3666,(R Z7254 u82 82),(R u65 Z238 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2001,(R Z5990 u68 68),Z2001,Z2001⟩,⟨(R Z2775 u22 22),(R Z6772 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R (R Z7510 u88 88) u118 118),(R u65 Z446 65)⟩,⟨(R u90 Z1326 90),Z5184,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2145,Z6160,Z2145,Z2145⟩,⟨(R Z2988 u26 26),(R Z6853 u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z694,(R Z4722 u124 124),Z7617,Z694⟩,⟨Z1500,(R Z5484 u112 112),Z1500,Z1500⟩,⟨Z2327,Z6438,Z2327,Z2327⟩,⟨Z3222,Z7006,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7167,(R u65 Z34 65)⟩,⟨Z949,(R Z4922 u76 76),(R Z7792 u118 118),Z949⟩,⟨(R u36 Z1825 36),(R (R Z5813 u102 102) u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2551 49),(R Z6711 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z300,Z3742,(R Z7289 u82 82),Z300⟩,⟨Z1132,(R Z5050 u76 76),Z1132,Z1132⟩,⟨Z2032,(R (R Z6022 u68 68) u118 118),Z2032,Z2032⟩,⟨(R u127 Z2847 127),(R (R Z6796 u68 68) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4077 u76 76),(R Z7530 u88 88),(R u90 Z502 90)⟩,⟨Z1364,Z5221,Z1364,Z1364⟩,⟨Z2171,(R Z6210 u82 82),Z2171,Z2171⟩,⟨(R u63 Z3031 63),(R Z6878 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z719,Z4751,(R Z7650 u118 118),Z719⟩,⟨(R u90 Z1539 90),Z5601,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2354,(R Z6526 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R Z7036 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3553,(R Z7195 u82 82),Z88⟩,⟨Z975,(R Z4961 u76 76),Z7831,Z975⟩,⟨Z1881,(R Z5857 u112 112),Z1881,Z1881⟩,⟨(R u113 Z2633 113),(R Z6732 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z353,Z3774,Z7355,Z353⟩,⟨Z1189,(R Z5093 u102 102),Z1189,Z1189⟩,⟨(R u36 Z2048 36),Z6066,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2902,(R (R Z6816 u68 68) u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u44 Z569 44),Z4326,(R Z7554 u88 88),(R u44 Z569 44)⟩,⟨Z1399,(R (R Z5281 u102 102) u112 112),Z1399,Z1399⟩,⟨Z2231,(R Z6294 u88 88),Z2231,Z2231⟩,⟨Z3124,(R Z6907 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z747 79),Z4783,Z7690,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5661 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2380,Z6566,Z2380,Z2380⟩,⟨(R u63 Z3269 63),(R Z7085 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3614,(R Z7220 u82 82),(R u36 Z161 36)⟩,⟨Z992,(R (R Z5000 u76 76) u124 124),Z992,Z992⟩,⟨Z1930,Z5931,Z1930,Z1930⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R (R Z6750 u68 68) u82 82) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3848,Z7437,(R (R Z402 u68 68) u88 88)⟩,⟨(R Z1260 u26 26),Z5143,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2112,Z6106,Z2112,Z2112⟩,⟨Z2935,(R Z6835 u68 68),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z648 79),(R Z4545 u124 124),(R Z7595 u118 118),(R u79 Z648 79)⟩,⟨Z1447,(R Z5439 u112 112),Z1447,Z1447⟩,⟨(R u44 Z2255 44),(R Z6378 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3177,(R Z6969 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z766 15),(R Z4850 u102 102),Z7731,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5722 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,(R Z6622 u118 118),Z2478,Z2478⟩,⟨Z3327,Z7111,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z7148,(R u1 Z18 1)⟩,⟨Z924,(R Z4904 u76 76),Z7758,Z924⟩,⟨Z1809,(R Z5793 u102 102),Z1809,Z1809⟩,⟨(R u113 Z2539 113),Z6691,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z262,Z3684,(R Z7261 u82 82),Z262⟩,⟨(R u86 Z1058 86),(R (R Z5034 u76 76) u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2007,(R Z5996 u68 68),Z2007,Z2007⟩,⟨(R Z2779 u22 22),(R (R Z6777 u68 68) u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z452 65),Z3991,(R Z7516 u88 88),(R u65 Z452 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5188 u112 112) u124 124),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2149 44),(R Z6170 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2997,(R Z6857 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z704,(R Z4738 u76 76),Z7627,Z704⟩,⟨Z1516,(R Z5495 u112 112),Z1516,Z1516⟩,⟨Z2338,Z6447,Z2338,Z2338⟩,⟨(R Z3227 u118 118),Z7013,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z7171,(R u1 Z38 1)⟩,⟨Z960,(R (R Z4928 u76 76) u102 102),Z7800,Z960⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5819 u112 112),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6718 u68 68),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3756,(R Z7308 u88 88),(R u15 Z317 15)⟩,⟨Z1142,(R (R Z5054 u76 76) u124 124),Z1142,Z1142⟩,⟨(R u36 Z2036 36),(R Z6027 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2859,(R (R Z6800 u68 68) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4106 u76 76) u112 112),(R Z7536 u88 88),(R Z507 u76 76)⟩,⟨Z1370,Z5247,Z1370,Z1370⟩,⟨Z2181,(R (R Z6226 u82 82) u118 118),Z2181,Z2181⟩,⟨(R u127 Z3056 127),(R Z6882 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z723,(R Z4759 u102 102),Z7664,Z723⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5621 u102 102) u112 112),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2359,Z6539,Z2359,Z2359⟩,⟨(R u127 Z3255 127),(R Z7043 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3561,(R (R Z7205 u82 82) u88 88),(R u1 Z102 1)⟩,⟨Z979,(R Z4965 u76 76),Z7841,Z979⟩,⟨Z1896,(R Z5862 u124 124),Z1896,Z1896⟩,⟨Z2645,(R Z6736 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z365,Z3816,Z7385,Z365⟩,⟨Z1199,(R Z5100 u124 124),Z1199,Z1199⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6075,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6821 u68 68),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4354 u112 112),(R Z7563 u88 88),(R u44 Z580 44)⟩,⟨Z1403,Z5297,Z1403,Z1403⟩,⟨(R Z2238 u108 108),Z6311,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3137 63),(R Z6914 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4804 u102 102),Z7702,(R u79 Z751 79)⟩,⟨Z1627,Z5692,Z1627,Z1627⟩,⟨(R (R Z2395 u102 102) u112 112),Z6590,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3273 63),(R Z7092 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3618,(R Z7234 u82 82),(R u1 Z201 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5005 u76 76),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1934,(R Z5955 u68 68),Z1934,Z1934⟩,⟨(R u49 Z2706 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z406,Z3861,Z7476,Z406⟩,⟨(R u90 Z1267 90),Z5147,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2133,Z6122,Z2133,Z2133⟩,⟨(R u113 Z2947 113),(R Z6839 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4597 u102 102),Z7601,(R u79 Z659 79)⟩,⟨Z1470,Z5447,Z1470,Z1470⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6398 u88 88),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3192,Z6975,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z787 79),(R Z4857 u124 124),Z7737,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5730 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),Z6631,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R Z7116 u118 118),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7154,(R u65 Z22 65)⟩,⟨Z935,(R Z4910 u76 76),(R Z7766 u118 118),Z935⟩,⟨(R Z1815 u100 100),(R Z5801 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2543 49),Z6698,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z275,Z3703,(R Z7269 u82 82),Z275⟩,⟨(R u86 Z1110 86),(R (R Z5040 u76 76) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2016,(R Z6006 u68 68),Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6784 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4018,(R Z7521 u88 88),(R Z480 u26 26)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5192 u124 124),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2153,(R Z6186 u82 82),Z2153,Z2153⟩,⟨(R u90 Z3009 90),(R Z6862 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z710,(R Z4743 u76 76),Z7631,Z710⟩,⟨(R u86 Z1528 86),(R Z5505 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2343,Z6478,Z2343,Z2343⟩,⟨(R u63 Z3235 63),Z7019,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R Z7178 u82 82),(R u1 Z42 1)⟩,⟨Z966,(R Z4936 u76 76),(R Z7813 u118 118),Z966⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5833 u112 112) u124 124),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2607 49),(R Z6722 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3761,(R Z7316 u88 88),(R u79 Z334 79)⟩,⟨Z1168,Z5060,Z1168,Z1168⟩,⟨Z2040,(R Z6035 u82 82),Z2040,Z2040⟩,⟨Z2875,(R (R Z6805 u68 68) u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4115 u76 76) u124 124),(R Z7543 u88 88),(R u15 Z531 15)⟩,⟨Z1381,(R Z5259 u102 102),Z1381,Z1381⟩,⟨(R Z2185 u108 108),Z6242,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4769,Z7672,(R u15 Z735 15)⟩,⟨Z1553,Z5637,Z1553,Z1553⟩,⟨Z2363,Z6554,Z2363,Z2363⟩,⟨(R u127 Z3260 127),(R Z7052 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,(R (R Z7209 u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z983,(R Z4984 u76 76),(R Z7852 u118 118),Z983⟩,⟨(R Z1918 u102 102),(R (R Z5869 u112 112) u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u36 Z2666 36),(R Z6740 u68 68),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z372,Z3829,(R Z7401 u88 88),Z372⟩,⟨(R Z1203 u22 22),(R Z5125 u124 124),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6090,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2917 49),(R Z6826 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z620 15),Z4366,Z7568,(R u15 Z620 15)⟩,⟨Z1413,(R Z5307 u112 112),Z1413,Z1413⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6342 u118 118),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3153 127),(R Z6949 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z758,Z4812,(R Z7710 u118 118),Z758⟩,⟨Z1644,(R (R Z5703 u112 112) u124 124),Z1644,Z1644⟩,⟨(R (R Z2400 u102 102) u112 112),Z6603,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3299 127),Z7098,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z218,Z3635,(R Z7240 u82 82),Z218⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5009 u76 76),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1938,(R (R Z5962 u68 68) u82 82),Z1938,Z1938⟩,⟨(R u113 Z2739 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,(R Z7491 u88 88),(R u1 Z415 1)⟩,⟨Z1280,(R (R Z5163 u102 102) u124 124),Z1280,Z1280⟩,⟨(R u44 Z2137 44),Z6134,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2956 113),(R Z6844 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z676,Z4646,Z7606,Z676⟩,⟨Z1490,(R Z5455 u102 102),Z1490,Z1490⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨Z3197,Z6992,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4873 u102 102),Z7744,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1737,(R Z5739 u112 112),Z1737,Z1737⟩,⟨(R u113 Z2525 113),(R Z6647 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z7125,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7159,(R u65 Z27 65)⟩,⟨Z939,(R (R Z4917 u76 76) u112 112),Z7779,Z939⟩,⟨(R u36 Z1821 36),(R Z5808 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2547 49),(R Z6704 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3735,(R (R Z7276 u82 82) u118 118),(R u86 Z285 86)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5045 u76 76) u124 124),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2028,(R Z6017 u68 68),Z2028,Z2028⟩,⟨(R u127 Z2837 127),(R Z6792 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4054 u76 76),(R Z7525 u88 88),(R Z485 u26 26)⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨Z2167,(R Z6198 u82 82),Z2167,Z2167⟩,⟨Z3018,(R (R Z6867 u68 68) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z715,(R (R Z4747 u76 76) u112 112),Z7643,Z715⟩,⟨(R u86 Z1534 86),Z5587,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2348,Z6494,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z7032 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R (R Z7186 u82 82) u118 118),(R u65 Z66 65)⟩,⟨Z971,(R (R Z4957 u76 76) u102 102),Z7820,Z971⟩,⟨(R u36 Z1837 36),(R (R Z5848 u112 112) u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2622 113),(R Z6728 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3765,Z7322,(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z5070,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2044,Z6050,Z2044,Z2044⟩,⟨Z2883,(R Z6811 u68 68),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z556 79),Z4210,(R Z7548 u88 88),(R u79 Z556 79)⟩,⟨Z1390,(R Z5266 u124 124),Z1390,Z1390⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨Z3086,(R Z6899 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z743 79),Z4777,(R Z7685 u118 118),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2367,Z6559,Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z7066 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3595,(R (R Z7214 u82 82) u88 88),(R Z139 u68 68)⟩,⟨Z987,(R Z4991 u76 76),Z987,Z987⟩,⟨Z1925,Z5879,Z1925,Z1925⟩,⟨Z2686,(R (R Z6746 u68 68) u118 118),Z2686,Z2686⟩⟩,⟨⟨Z383,Z3837,(R (R Z7409 u88 88) u118 118),Z383⟩,⟨Z1235,Z5135,Z1235,Z1235⟩,⟨Z2107,(R Z6095 u118 118),Z2107,Z2107⟩,⟨(R u49 Z2927 49),(R Z6830 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z643,Z4482,Z7590,Z643⟩,⟨(R u90 Z1421 90),Z5311,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6358 u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3164 127),(R Z6956 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4836 u124 124),(R Z7716 u118 118),(R u15 Z762 15)⟩,⟨(R Z1657 u88 88),(R Z5707 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6615,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,Z7106,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3642,(R Z7248 u82 82),(R u65 Z227 65)⟩,⟨(R Z1044 u22 22),(R (R Z5022 u76 76) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1942,(R (R Z5974 u68 68) u88 88),Z1942,Z1942⟩,⟨(R Z2750 u118 118),(R (R Z6765 u68 68) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R Z7502 u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1318 90),Z5177,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2141,Z6143,Z2141,Z2141⟩,⟨Z2966,(R Z6848 u68 68),Z2966,Z2966⟩⟩,⟨⟨Z688,Z4698,Z7611,Z688⟩,⟨Z1495,(R Z5462 u124 124),Z1495,Z1495⟩,⟨Z2312,Z6418,Z2312,Z2312⟩,⟨Z3209,Z6998,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4892 u124 124),Z7748,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5746,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),Z6662,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,Z7131,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,Z7142,(R u1 Z9 1)⟩,⟨(R Z888 u26 26),(R Z4901 u124 124),Z7755,(R Z888 u26 26)⟩,⟨Z1785,Z5751,Z1785,Z1785⟩,⟨(R u113 Z2534 113),Z6671,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3668,(R (R Z7255 u82 82) u118 118),(R u65 Z239 65)⟩,⟨(R u86 Z1052 86),(R (R Z5028 u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2002,(R Z5991 u68 68),Z2002,Z2002⟩,⟨(R Z2776 u22 22),(R Z6773 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R Z7511 u88 88),(R u65 Z447 65)⟩,⟨(R u90 Z1327 90),(R Z5185 u124 124),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2146,(R Z6162 u118 118),Z2146,Z2146⟩,⟨(R Z2989 u26 26),(R (R Z6854 u68 68) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z695,(R Z4733 u76 76),Z7619,Z695⟩,⟨Z1503,Z5491,Z1503,Z1503⟩,⟨Z2328,(R Z6442 u118 118),Z2328,Z2328⟩,⟨(R Z3224 u118 118),(R Z7007 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z7168 u118 118),Z35⟩,⟨Z950,(R Z4924 u76 76),(R Z7794 u118 118),Z950⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5814 u102 102) u124 124),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2569 113),(R Z6713 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3745,(R (R Z7290 u82 82) u118 118),(R u15 Z308 15)⟩,⟨Z1135,(R (R Z5051 u76 76) u112 112),Z1135,Z1135⟩,⟨Z2033,(R (R Z6023 u68 68) u118 118),Z2033,Z2033⟩,⟨(R u127 Z2849 127),(R (R Z6797 u68 68) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z503,(R Z4078 u76 76),(R Z7532 u88 88),Z503⟩,⟨Z1366,Z5236,Z1366,Z1366⟩,⟨Z2172,(R Z6218 u82 82),Z2172,Z2172⟩,⟨(R u63 Z3035 63),(R (R Z6879 u68 68) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z720,Z4753,Z7653,Z720⟩,⟨(R u86 Z1540 86),(R Z5604 u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2356,Z6534,Z2356,Z2356⟩,⟨(R u127 Z3252 127),(R Z7037 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3555,(R (R Z7202 u82 82) u88 88),(R u1 Z90 1)⟩,⟨Z976,(R (R Z4962 u76 76) u112 112),(R Z7832 u118 118),Z976⟩,⟨Z1892,(R (R Z5858 u112 112) u124 124),Z1892,Z1892⟩,⟨(R u113 Z2634 113),(R Z6733 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z354,Z3794,Z7359,Z354⟩,⟨Z1190,Z5095,Z1190,Z1190⟩,⟨(R u36 Z2049 36),Z6067,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2906 u118 118),(R Z6817 u68 68),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z576,Z4327,(R Z7556 u88 88),Z576⟩,⟨Z1400,(R Z5282 u102 102),Z1400,Z1400⟩,⟨Z2235,Z6298,Z2235,Z2235⟩,⟨(R u63 Z3125 63),(R Z6909 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4800,Z7693,(R u79 Z748 79)⟩,⟨Z1606,(R (R Z5676 u102 102) u112 112),Z1606,Z1606⟩,⟨Z2381,Z6567,Z2381,Z2381⟩,⟨(R u63 Z3270 63),(R Z7086 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z162,Z3615,(R Z7224 u82 82),Z162⟩,⟨Z994,(R Z5001 u76 76),Z994,Z994⟩,⟨Z1931,Z5943,Z1931,Z1931⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6751 u68 68) u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R Z403 u88 88),Z3849,Z7450,(R Z403 u88 88)⟩,⟨(R u90 Z1262 90),(R Z5144 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2113,Z6110,Z2113,Z2113⟩,⟨(R u113 Z2940 113),(R Z6836 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4546 u124 124),Z7596,(R u79 Z656 79)⟩,⟨Z1452,Z5440,Z1452,Z1452⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6386 u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3182,Z6970,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z767 15),Z4853,Z7733,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5723 u102 102) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6623 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3342,Z7112,Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z7149,(R u65 Z19 65)⟩,⟨Z925,(R Z4906 u76 76),Z7763,Z925⟩,⟨(R Z1812 u100 100),(R (R Z5794 u102 102) u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2540 113),Z6692,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3686,(R Z7262 u82 82),(R Z268 u22 22)⟩,⟨(R u86 Z1059 86),(R Z5036 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2009,(R Z5998 u68 68),Z2009,Z2009⟩,⟨Z2806,(R Z6778 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z455,Z3998,(R Z7518 u88 88),Z455⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5189 u112 112),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u44 Z2150 44),(R Z6174 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z2998 90),(R Z6859 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z706,(R Z4739 u76 76),(R Z7628 u118 118),Z706⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5497 u124 124),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2339,Z6454,Z2339,Z2339⟩,⟨(R Z3228 u118 118),(R Z7014 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R Z7172 u118 118),(R u1 Z39 1)⟩,⟨Z961,(R (R Z4933 u76 76) u112 112),(R Z7801 u118 118),Z961⟩,⟨(R u36 Z1830 36),(R Z5824 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2594,(R Z6719 u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z320 15),Z3758,(R Z7310 u88 88),(R u15 Z320 15)⟩,⟨Z1151,(R Z5055 u76 76),Z1151,Z1151⟩,⟨(R u36 Z2037 36),Z6030,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2863,(R (R Z6802 u68 68) u88 88),Z2863,Z2863⟩⟩,⟨⟨Z512,(R (R Z4108 u76 76) u112 112),(R (R Z7537 u88 88) u118 118),Z512⟩,⟨Z1371,Z5251,Z1371,Z1371⟩,⟨Z2182,(R Z6230 u82 82),Z2182,Z2182⟩,⟨(R u127 Z3057 127),(R (R Z6883 u68 68) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4764 u112 112),(R Z7665 u118 118),(R u15 Z728 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5623 u102 102) u124 124),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2360,Z6543,Z2360,Z2360⟩,⟨(R u127 Z3256 127),(R Z7046 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R (R Z7206 u82 82) u88 88),(R u1 Z104 1)⟩,⟨Z980,(R Z4979 u76 76),(R Z7849 u118 118),Z980⟩,⟨Z1897,(R (R Z5864 u112 112) u124 124),Z1897,Z1897⟩,⟨Z2647,(R Z6737 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z366,Z3817,Z7392,Z366⟩,⟨Z1200,Z5101,Z1200,Z1200⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6078,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6822 u68 68),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4361 u124 124),(R (R Z7564 u88 88) u118 118),(R u44 Z581 44)⟩,⟨Z1404,(R Z5299 u112 112),Z1404,Z1404⟩,⟨(R Z2240 u108 108),Z6318,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z6915 u82 82) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4809 u112 112),Z7705,(R u79 Z752 79)⟩,⟨Z1629,(R Z5696 u124 124),Z1629,Z1629⟩,⟨(R (R Z2396 u102 102) u112 112),Z6591,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),(R (R Z7093 u88 88) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3619,(R Z7235 u82 82),(R u1 Z206 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5006 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1935,(R Z5957 u68 68),Z1935,Z1935⟩,⟨(R u49 Z2707 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3864,Z7483,(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),(R Z5158 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2134,Z6126,Z2134,Z2134⟩,⟨(R u113 Z2952 113),(R Z6840 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4630,Z7602,(R u79 Z660 79)⟩,⟨Z1471,(R Z5450 u112 112),Z1471,Z1471⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6399 u88 88),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3194,Z6978,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z792 79),Z4858,Z7738,(R u79 Z792 79)⟩,⟨Z1712,(R Z5734 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2515 49),Z6639,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3366,Z7118,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7155,(R u65 Z24 65)⟩,⟨Z936,(R (R Z4912 u76 76) u102 102),Z7767,Z936⟩,⟨Z1817,(R (R Z5803 u102 102) u112 112),Z1817,Z1817⟩,⟨(R u49 Z2544 49),Z6699,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3704,(R (R Z7270 u82 82) u118 118),(R u86 Z276 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5041 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2024,(R Z6007 u68 68),Z2024,Z2024⟩,⟨(R u63 Z2824 63),(R Z6785 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4034 u112 112),(R Z7522 u88 88),(R Z482 u26 26)⟩,⟨Z1341,Z5210,Z1341,Z1341⟩,⟨Z2154,(R Z6190 u82 82),Z2154,Z2154⟩,⟨(R u90 Z3010 90),(R Z6863 u68 68),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z712,(R Z4744 u76 76),(R Z7632 u118 118),Z712⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5506 u124 124),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2344,Z6482,Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R Z7020 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R Z7181 u82 82),(R u1 Z43 1)⟩,⟨Z967,(R Z4953 u76 76),(R Z7815 u118 118),Z967⟩,⟨(R u36 Z1834 36),(R Z5835 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2609 49),(R Z6723 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3762,(R Z7317 u88 88),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),Z5062,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2041 36),Z6038,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2878,(R Z6808 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4116 u76 76) u124 124),(R (R Z7544 u88 88) u118 118),(R u79 Z550 79)⟩,⟨Z1382,Z5261,Z1382,Z1382⟩,⟨(R Z2186 u108 108),Z6254,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3068 u124 124),Z6893,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z739 15),Z4772,(R Z7676 u118 118),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5647 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2364,Z6555,Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R Z7054 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R (R Z7211 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z984,(R (R Z4987 u76 76) u112 112),Z984,Z984⟩,⟨(R Z1919 u102 102),(R Z5870 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u36 Z2667 36),(R Z6741 u68 68),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z375,Z3830,(R Z7403 u88 88),Z375⟩,⟨(R Z1204 u22 22),Z5126,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2083,Z6091,Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R (R Z6827 u68 68) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z621 15),Z4438,Z7581,(R u15 Z621 15)⟩,⟨Z1414,(R (R Z5308 u112 112) u124 124),Z1414,Z1414⟩,⟨(R u44 Z2248 44),Z6346,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3154 127),(R Z6951 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4827,Z7712,(R u15 Z759 15)⟩,⟨(R Z1653 u88 88),(R Z5704 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6606,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7099,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3637,(R Z7241 u82 82),(R u65 Z221 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R Z5010 u76 76) u124 124),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1939,(R (R Z5963 u68 68) u82 82),Z1939,Z1939⟩,⟨(R u113 Z2743 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3874,(R Z7494 u88 88),(R u1 Z423 1)⟩,⟨Z1287,(R Z5164 u102 102),Z1287,Z1287⟩,⟨(R u44 Z2138 44),Z6138,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2958 113),(R Z6845 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z677,(R Z4678 u112 112),Z7608,Z677⟩,⟨Z1491,Z5457,Z1491,Z1491⟩,⟨Z2300,Z6411,Z2300,Z2300⟩,⟨Z3199,Z6993,Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4879 u112 112),Z7745,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1758,(R Z5741 u124 124),Z1758,Z1758⟩,⟨(R u113 Z2526 113),Z6651,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z7128,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,Z7160,(R u65 Z28 65)⟩,⟨Z940,(R Z4918 u76 76),Z7781,Z940⟩,⟨(R u36 Z1822 36),(R Z5810 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2548 49),Z6706,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3738,(R Z7280 u82 82),(R u86 Z287 86)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5046 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2029,(R Z6018 u68 68),Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R (R Z6793 u68 68) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4061 u76 76),(R Z7527 u88 88),(R u90 Z491 90)⟩,⟨Z1356,(R Z5218 u112 112),Z1356,Z1356⟩,⟨Z2168,(R Z6202 u82 82),Z2168,Z2168⟩,⟨(R u63 Z3019 63),(R Z6868 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z716,(R Z4748 u76 76),Z7644,Z716⟩,⟨(R u86 Z1535 86),Z5591,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2350,Z6495,Z2350,Z2350⟩,⟨(R u127 Z3248 127),Z7033,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,(R (R Z7188 u82 82) u88 88),(R u65 Z68 65)⟩,⟨Z972,(R Z4958 u76 76),Z7827,Z972⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5849 u112 112),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2623 113),(R (R Z6729 u68 68) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3769,Z7331,(R u79 Z344 79)⟩,⟨Z1181,(R Z5071 u124 124),Z1181,Z1181⟩,⟨Z2045,Z6054,Z2045,Z2045⟩,⟨Z2884,(R Z6812 u68 68),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z557 79),Z4230,(R Z7549 u88 88),(R u79 Z557 79)⟩,⟨Z1392,Z5267,Z1392,Z1392⟩,⟨(R u44 Z2191 44),Z6282,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3087 44),Z6900,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4780 u112 112),(R Z7687 u118 118),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5656,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2368,Z6560,Z2368,Z2368⟩,⟨(R u63 Z3266 63),Z7070,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3596,(R Z7217 u82 82),(R u36 Z150 36)⟩,⟨Z988,(R (R Z4993 u76 76) u102 102),Z988,Z988⟩,⟨Z1927,Z5883,Z1927,Z1927⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6747 u68 68),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z394,Z3842,(R Z7410 u88 88),Z394⟩,⟨Z1248,(R Z5136 u124 124),Z1248,Z1248⟩,⟨Z2108,Z6098,Z2108,Z2108⟩,⟨(R u49 Z2929 49),(R Z6831 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4498 u112 112),Z7591,(R u79 Z645 79)⟩,⟨(R u90 Z1422 90),(R Z5312 u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u44 Z2252 44),(R Z6362 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3165 127),(R (R Z6957 u88 88) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4838,Z7727,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5717 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6617,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z7108,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3649,(R Z7249 u82 82),(R u65 Z232 65)⟩,⟨(R Z1045 u22 22),(R (R Z5023 u76 76) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1943,(R Z5978 u68 68),Z1943,Z1943⟩,⟨Z2764,(R Z6767 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z7505 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),(R Z5179 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2142,Z6146,Z2142,Z2142⟩,⟨Z2977,(R Z6849 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z689,(R Z4710 u112 112),Z7612,Z689⟩,⟨Z1496,Z5463,Z1496,Z1496⟩,⟨Z2318,Z6422,Z2318,Z2318⟩,⟨Z3210,(R Z6999 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4896 u124 124),Z7750,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u102 102),(R Z5747 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2530 113),Z6663,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,Z7133,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30651 ok30651)
